"""Resource events from the Routes flow-events-topic and flow-events-forward: which namespace an event asks to check."""

from __future__ import annotations

import json
from collections.abc import Mapping
from typing import Any

from .resources import FLOW_API, STATEMENT_API

# Chthonios publishes an event for reads and for verbs too. Only writes change a flow, and the service's own reads
# would loop.
WRITES = frozenset({"create", "update", "patch", "delete"})
# Never FlowCheck or FlowEmit: the service writes them.
PARTS = frozenset({"Flow", "Node", "Edge", "Proof"})


def _find_resource(body: Any, depth: int = 0) -> dict | None:
    """The resource in the body: the body itself, or inside a wrapper. A reference isn't one, having no metadata."""
    if depth > 4 or not isinstance(body, dict):
        return None
    if isinstance(body.get("kind"), str) and isinstance(body.get("metadata"), dict):
        return body
    for value in body.values():
        found = _find_resource(value, depth + 1)
        if found:
            return found
    return None


def namespace_of(body: Any, headers: Mapping[str, str]) -> str | None:
    """The namespace to check after this event, or None when it changes no flow. The body may be the resource, a
    wrapper that holds it, or either as JSON text."""
    if (headers.get("x-chth-iac-event-verb") or "").lower() not in WRITES:
        return None
    if isinstance(body, (bytes, bytearray)):
        body = body.decode("utf-8", "replace")
    if isinstance(body, str):
        try:
            body = json.loads(body)
        except ValueError:
            body = None
    doc = _find_resource(body) or {}
    api = headers.get("x-chth-iac-event-api-version") or doc.get("apiVersion")
    kind = headers.get("x-chth-iac-event-kind") or doc.get("kind")
    ns = headers.get("x-chth-iac-event-namespace") or (doc.get("metadata") or {}).get("namespace")
    if api == FLOW_API and kind in PARTS:
        return ns
    if api == STATEMENT_API and kind == "Statement":
        context = (doc.get("spec") or {}).get("context")
        if isinstance(context, dict) and context.get("kind") == "Flow" and context.get("apiVersion", FLOW_API) == FLOW_API:
            return ns
    return None
