"""Checks stored flows and writes what the Lean program found, as a FlowCheck beside each Flow."""

from __future__ import annotations

import logging
import threading
from datetime import datetime, timezone
from typing import Any

import httpx

from .lean import LeanRefused
from .resources import FLOW_API, STATEMENT_API, FlowExportError, _name, export, proofs

log = logging.getLogger("flow.checker")

COMPARED = ("status", "graph", "faults", "obligations", "unreached")
# What says an emit record is of the same emit as the one stored.
EMITTED = ("emits", "binding", "graph", "output", "generator", "verdict")


def check_name(flow: str) -> str:
    return f"{flow}-check"


def _without_nulls(value: Any) -> Any:
    """The value as the Chthonios server keeps it: a field whose value is null may be left out."""
    if isinstance(value, dict):
        return {k: _without_nulls(v) for k, v in value.items() if v is not None}
    if isinstance(value, list):
        return [_without_nulls(v) for v in value]
    return value


def _same(stored: dict | None, found: dict, fields=COMPARED) -> bool:
    kept = ((stored or {}).get("spec") or {}).get("flow") or {}
    return all(_without_nulls(kept.get(f)) == _without_nulls(found.get(f)) for f in fields)


class RecordRefused(Exception):
    """Chthonios won't keep the emit's record, so the emit isn't given either."""


class NoSuchFlow(KeyError):
    """The flow isn't stored in the namespace."""


class Checker:
    def __init__(self, client, lean, version: str):
        self.client, self.lean, self.version = client, lean, version
        # One check at a time, so that a slow check never overwrites the result of a later one.
        self._lock = threading.Lock()

    def _read(self, ns: str) -> tuple[list[dict], dict[str, str]]:
        """The namespace's flow resources, proofs and Statements, and each Flow's name as stored, by its lower-cased name."""
        docs = [d for api, kind in ((FLOW_API, "Flow"), (FLOW_API, "Node"), (FLOW_API, "Edge"), (FLOW_API, "Proof"),
                                    (STATEMENT_API, "Statement"))
                for d in self.client.list(api, ns, kind)]
        return docs, {d["metadata"]["name"].lower(): d["metadata"]["name"] for d in docs if d["kind"] == "Flow"}

    def flow_file(self, ns: str, name: str) -> dict:
        """The stored flow and the flows it runs, as the Lean program reads them."""
        docs, names = self._read(ns)
        if name.lower() not in names:
            raise NoSuchFlow(name)
        return export(docs, [name])

    def _find(self, docs: list[dict], flow: str) -> dict:
        """What a check of one flow finds, without who found it."""
        def unsound(message: str) -> dict:
            return {"status": "unsound", "faults": [{"subject": flow, "message": message}], "obligations": [], "unreached": []}
        try:
            flows = export(docs, [flow])
        except FlowExportError as e:
            return unsound(str(e))
        # Lean's digest, so that a FlowCheck and a package emitted from the same graph name it alike.
        try:
            graph = {"graph": self.lean.digest(flows)}
        except LeanRefused as e:
            return unsound(str(e))
        # This flow's proofs only: a flow it runs has a check of its own. Lean checks each against the flow as it is now.
        stored = [p for p in proofs(docs) if p["flow"] == flow]
        try:
            check = next(c for c in self.lean.check(flows, stored) if c["flow"] == flow)
        except LeanRefused as e:
            return {**unsound(str(e)), **graph}
        except RuntimeError as e:
            # The program crashed or ran out of time, which a stored proof can cause. Nothing is known about the flow
            # as it is now, so the check that is stored must not go on saying what was true of another graph.
            log.error("%s: the check didn't finish: %s", flow, e)
            return {"status": "open", "faults": [{"subject": flow, "message": f"the check didn't finish: {str(e)[:500]}"}],
                    "obligations": [], "unreached": [], **graph}
        for stray in check.get("strays", []):
            log.info("%s: the proof %s isn't used: %s", flow, stray["proof"], stray["reason"].splitlines()[0])
        # The stored check has no field for these, so the log is where they are kept.
        for what in check.get("unchecked", []):
            log.info("%s: unchecked: %s", flow, what)
        return {**{f: check[f] for f in COMPARED if f in check}, **graph}

    def _check(self, ns: str, docs: list[dict], flow: str, stored_name: str) -> dict:
        found = self._find(docs, flow)
        stored = self.client.get(FLOW_API, ns, "FlowCheck", check_name(flow))
        if _same(stored, found):
            log.info("%s/%s: %s, as before", ns, flow, found["status"])
            return stored
        now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        doc = {"apiVersion": FLOW_API, "kind": "FlowCheck", "metadata": {"name": check_name(flow), "namespace": ns},
               "spec": {"flow": {"checks": {"apiVersion": FLOW_API, "kind": "Flow", "name": stored_name}, **found,
                                 "computedBy": f"chthonios-context-flow-server {self.version}, {now}"}}}
        self.client.apply([doc])
        log.info("%s/%s: %s, %d faults, written", ns, flow, found["status"], len(found["faults"]))
        return doc

    def check_flow(self, ns: str, name: str) -> dict:
        """Checks one flow now. Raises NoSuchFlow when it isn't stored."""
        with self._lock:
            docs, names = self._read(ns)
            if name.lower() not in names:
                raise NoSuchFlow(name)
            return self._check(ns, docs, name.lower(), names[name.lower()])

    def emit_flow(self, ns: str, name: str, binding: dict, allow_open: bool = False) -> dict:
        """Emits one stored flow as a package and keeps a FlowEmit of it: the digests, never the files. Replies with what
        the program gave, and the record's name. Raises NoSuchFlow, or LeanRefused when the flow isn't emitted."""
        with self._lock:
            docs, names = self._read(ns)
            flow = name.lower()
            if flow not in names:
                raise NoSuchFlow(name)
            flows = export(docs, [flow])
            emitted = {f["name"].lower() for f in flows["flows"]}
            # The proofs of every flow in the package: the program checks each before it emits.
            reply = self.lean.emit(flows, flow, [p for p in proofs(docs) if p["flow"] in emitted], binding, allow_open)
            record = f"{flow}-{reply['binding']['package']}"
            found = {"emits": {"apiVersion": FLOW_API, "kind": "Flow", "name": names[flow]}, "binding": reply["binding"],
                     "graph": reply["digest"], "output": reply["output"], "generator": reply["generator"], "verdict": reply["verdict"]}
            if _same(self.client.get(FLOW_API, ns, "FlowEmit", record), found, EMITTED):
                log.info("%s/%s: emitted as %s, as before", ns, flow, record)
            else:
                now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                doc = {"apiVersion": FLOW_API, "kind": "FlowEmit", "metadata": {"name": record, "namespace": ns},
                       "spec": {"flow": {**found, "computedBy": f"chthonios-context-flow-server {self.version}, {now}"}}}
                try:
                    self.client.apply([doc])
                except httpx.HTTPStatusError as e:
                    if e.response.status_code >= 500:
                        raise
                    # A name the server won't take, most likely: the flow's name and the package's are too long together.
                    raise RecordRefused(f"Chthonios won't keep the record {record}: {e.response.text[:500]}") from None
                log.info("%s/%s: emitted as %s, %s, written", ns, flow, record, reply["verdict"])
            return {**reply, "record": record}

    def check_namespace(self, ns: str) -> list[dict]:
        """Checks every flow in the namespace, and deletes the FlowCheck and each FlowEmit of a flow that is gone."""
        with self._lock:
            docs, names = self._read(ns)
            log.info("checking %s: %d flows", ns, len(names))
            for p in proofs(docs):
                if p["flow"] not in names:
                    log.info("%s: the proof %s is for the flow %s, which isn't stored", ns, p["name"], p["flow"])
            checks = []
            for flow in sorted(names):
                try:
                    checks.append(self._check(ns, docs, flow, names[flow]))
                except Exception:
                    log.exception("checking %s/%s failed; the check verb repairs it", ns, flow)
            wanted = {check_name(flow) for flow in names}
            for left in self.client.list(FLOW_API, ns, "FlowCheck"):
                if left["metadata"]["name"].lower() not in wanted:
                    self.client.delete(FLOW_API, ns, "FlowCheck", left["metadata"]["name"])
                    log.info("%s: deleted %s, whose flow is gone", ns, left["metadata"]["name"])
            for left in self.client.list(FLOW_API, ns, "FlowEmit"):
                if _name(((left.get("spec") or {}).get("flow") or {}).get("emits")) not in names:
                    self.client.delete(FLOW_API, ns, "FlowEmit", left["metadata"]["name"])
                    log.info("%s: deleted the record %s, whose flow is gone", ns, left["metadata"]["name"])
            return checks
