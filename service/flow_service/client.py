"""A small client for the Chthonios server's resource API."""

from __future__ import annotations

import json
from urllib.parse import quote

import httpx

PAGE = 500


class Chthonios:
    def __init__(self, base: str, http: httpx.Client | None = None, timeout: float = 60.0):
        self.base = base.rstrip("/")
        self.http = http or httpx.Client(timeout=timeout)

    def _url(self, ns: str, kind: str, name: str | None = None) -> str:
        return "/".join([self.base, "namespaces", quote(ns, safe=""), kind] + ([quote(name, safe="")] if name else []))

    def get(self, api: str, ns: str, kind: str, name: str) -> dict | None:
        r = self.http.get(self._url(ns, kind, name), params={"apiVersion": api})
        if r.status_code == 404:
            return None
        r.raise_for_status()
        return r.json()

    def list(self, api: str, ns: str, kind: str) -> list[dict]:
        out: list[dict] = []
        while True:
            r = self.http.get(self._url(ns, kind), params={"apiVersion": api, "limit": PAGE, "offset": len(out)})
            if r.status_code == 404:
                return out
            r.raise_for_status()
            reply = r.json()
            items = reply["spec"]["items"]
            out += items
            # The server may give pages smaller than the one asked for, and then says that there is more.
            if not items or (len(items) < PAGE and not (reply.get("metadata") or {}).get("continue")):
                return out

    def apply(self, docs: list[dict]) -> None:
        # JSON is YAML whose text is always quoted, so no reader takes text for a number or a date.
        body = "\n---\n".join(json.dumps(d, ensure_ascii=False) for d in docs)
        r = self.http.post(f"{self.base}/resources", content=body.encode(), headers={"Content-Type": "application/yaml"})
        r.raise_for_status()

    def delete(self, api: str, ns: str, kind: str, name: str) -> None:
        r = self.http.delete(self._url(ns, kind, name), params={"apiVersion": api})
        if r.status_code != 404:
            r.raise_for_status()
