"""The flow service's HTTP front: POST /events (from the Route flow-events-forward), POST /verbs (the Flow kind's check,
step, run, judge, emit, outline and trace, and the Binding kind's check, from the Route flow-verbs) and GET /health. Only the Chthonios server calls it.

Run with: uvicorn flow_service.app:build --factory --host 0.0.0.0 --port 8000
Environment: CHTHONIOS_BASE (default http://chthonios:8080/iac), FLOW_DEBOUNCE_SECONDS (default 2), FLOW_BOUND (how large
the values a check tries are; the Lean program's default without it), FLOW_LOG_LEVEL (default INFO)."""

from __future__ import annotations

import json
import logging
import os
from contextlib import asynccontextmanager
from typing import Any

from fastapi import FastAPI, Request
from fastapi.concurrency import run_in_threadpool
from fastapi.responses import JSONResponse

from . import __version__
from .checker import Checker, NoSuchBinding, NoSuchFlow, RecordRefused
from .client import Chthonios
from .events import namespace_of
from .lean import Lean, LeanRefused
from .resources import FlowExportError, is_name
from .worker import Debouncer

log = logging.getLogger("flow")

# The fields each verb needs. The Chthonios server has already checked the body against the verb's schema, in
# flow/verbs.yaml of chthonios-context.
NEEDS = {"check": (), "step": ("node", "input"), "run": ("input",), "outline": (), "trace": ("input",), "judge": ("node", "input", "output"), "emit": ("binding",)}
# A Binding has one verb, in flow-bind/verbs.yaml.
BINDING_VERBS = ("check",)


def refusal(status: int, message: str) -> JSONResponse:
    return JSONResponse({"error": message}, status_code=status)


def create_app(checker: Checker, debouncer: Debouncer) -> FastAPI:
    @asynccontextmanager
    async def lifespan(app):
        debouncer.start()
        yield
        debouncer.stop()
        debouncer.flush()

    app = FastAPI(title="chthonios flow", lifespan=lifespan)

    @app.post("/events")
    async def events(request: Request):
        h = request.headers
        ns = namespace_of(await request.body(), h)
        if ns:
            log.info("event %s %s %s/%s", h.get("x-chth-iac-event-verb"), h.get("x-chth-iac-event-kind"), ns, h.get("x-chth-iac-event-name"))
            debouncer.add(ns)
        return {"namespace": ns}

    def answer(verb: str, ns: str, name: str, body: dict[str, Any], kind: str = "flow") -> dict:
        if kind == "binding":
            return checker.check_binding(ns, name, body.get("allowOpen") is True)
        if verb == "check":
            return checker.check_flow(ns, name)
        if verb == "emit":
            return checker.emit_flow(ns, name, body["binding"], body.get("allowOpen") is True)
        flows, flow, lean = checker.flow_file(ns, name), name.lower(), checker.lean
        if verb == "step":
            return lean.step(flows, flow, body["node"], body["input"], body.get("answers"))
        if verb == "run":
            return lean.run(flows, flow, body["input"], body.get("answers"))
        if verb == "outline":
            return lean.outline(flows, flow)
        if verb == "trace":
            return lean.trace(flows, flow, body["input"], body.get("answers"))
        return lean.judge(flows, flow, body["node"], body["input"], body["output"], body.get("answers"))

    @app.post("/verbs")
    async def verbs(request: Request):
        h = request.headers
        verb, ns, name = (h.get(f"x-chth-iac-event-{x}") for x in ("verb", "namespace", "name"))
        for what, value in (("verb", verb), ("namespace", ns), ("name", name)):
            if not value:
                return refusal(400, f"no x-chth-iac-event-{what} header")
        # The kind the verb is of. Without the header it is a Flow, as before a Binding had a verb.
        kind = (h.get("x-chth-iac-event-kind") or "Flow").lower()
        if kind == "binding":
            if verb not in BINDING_VERBS:
                return refusal(400, f"a Binding has no verb {verb}. It has check, and a Flow's emit takes the binding's name")
        elif verb not in NEEDS:
            return refusal(400, f"unknown verb {verb}")
        try:
            body = json.loads(await request.body() or b"{}")
        except ValueError as e:
            return refusal(400, f"the body isn't JSON: {e}")
        if not isinstance(body, dict):
            return refusal(400, "the body must be an object")
        for field in (() if kind == "binding" else NEEDS[verb]):
            if field not in body:
                return refusal(400, f"{verb} needs the field {field}")
        if not isinstance(body.get("node", ""), str):
            return refusal(400, "the field node must be a node's name")
        if kind != "binding" and "binding" in body and not is_name(body["binding"]):
            return refusal(400, "the field binding must be the name of a Binding in the flow's namespace")
        try:
            return JSONResponse(await run_in_threadpool(answer, verb, ns, name, body, kind))
        except NoSuchFlow:
            return refusal(404, f"no flow is called {name} in {ns}")
        except NoSuchBinding as e:
            # A Flow's emit that names a binding which isn't there is a 400: the flow is there, and Chthonios gives a
            # 404's reason as its own text.
            return refusal(404 if kind == "binding" else 400, f"no Binding is called {e.args[0]} in {ns}")
        except (LeanRefused, FlowExportError, RecordRefused) as e:
            return refusal(400, str(e))
        except RuntimeError as e:
            # The program crashed or ran out of time. Nothing was written.
            return refusal(500, str(e)[:2000])

    @app.get("/health")
    def health():
        return {"status": "ok", "version": checker.version, "pending": debouncer.pending()}

    return app


def build() -> FastAPI:
    logging.basicConfig(level=os.environ.get("FLOW_LOG_LEVEL", "INFO"))
    logging.getLogger("httpx").setLevel(logging.WARNING)
    bound = os.environ.get("FLOW_BOUND")
    client = Chthonios(os.environ.get("CHTHONIOS_BASE", "http://chthonios:8080/iac"))
    checker = Checker(client, Lean(bound=int(bound) if bound else None), __version__)
    return create_app(checker, Debouncer(float(os.environ.get("FLOW_DEBOUNCE_SECONDS", "2")), checker.check_namespace))
