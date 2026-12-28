"""A service that answers the corpus check's four questions, to try live calls from the flow player.

It judges nothing: each answer is fixed. Run it with compose.yml, or with CALLS_DELAY_SECONDS=5 python3 -I service.py
"""
import json
import os
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

NODE, CALL = "x-chth-flow-node", "x-chth-flow-call"
ASKED, LOCK = {}, threading.Lock()  # How often each call has come.
CORPORA = {
    "handbook": ("c1", [("Claim", "claim-1"), ("Unit", "unit-1")]),
    "draft": ("c3", [("Claim", "claim-1"), ("Claim", "claim-2"), ("Unit", "unit-1")]),
    "empty": ("c2", []),
}
FAILED = {"claim-2"}  # The items that don't pass.


def case(tag, value):
    return {"tag": tag, "value": value}


def check_corpus(given):
    found = CORPORA.get(given["corpus"])
    if not found:
        return case("Failed", {"reason": "no such corpus"})
    check, items = found
    return case("Listed", {"check": check, "items": [case(kind, {"id": item}) for kind, item in items]})


def check_item(given):
    return case("Judged", {"verdict": {"tag": "Failed" if given["id"] in FAILED else "Passed"}})


def summarise(given):
    for check, items in CORPORA.values():
        if given["name"].startswith(check + "-"):
            failed = sum(item in FAILED for _, item in items)
            return case("Summary", {"passed": len(items) - failed, "failed": failed})
    return case("Failed", {"reason": "no such check"})


ANSWERS = {"check-corpus": check_corpus, "check-claim": check_item, "check-unit": check_item, "summarise-check": summarise}


def reply(node, given):
    """The status and the body. Three corpora go wrong on purpose."""
    corpus = given.get("corpus")
    if node == "asked":  # For the test: how often a call has come.
        return 200, json.dumps(ASKED.get(given["call"], 0)).encode()
    if corpus == "down":
        return 503, b"down for repairs"
    if corpus == "silent":
        return 200, b""
    if corpus == "garbled":
        return 200, b'He said "no"\nand hung up'
    if node.lower() not in ANSWERS:
        return 404, b"this service doesn't answer that node"
    return 200, json.dumps(ANSWERS[node.lower()](given)).encode()


class Handler(BaseHTTPRequestHandler):
    def do_POST(self):
        call = self.headers.get(CALL) or ""
        with LOCK:
            ASKED[call] = ASKED.get(call, 0) + 1
        text = self.rfile.read(int(self.headers.get("Content-Length") or 0))
        try:
            status, body = reply(self.headers.get(NODE) or "", json.loads(text))
        except (ValueError, KeyError, TypeError, AttributeError):
            status, body = 400, b"this isn't what the node is given"
        if self.headers.get(NODE) != "asked":
            time.sleep(float(os.environ.get("CALLS_DELAY_SECONDS") or 0))
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


if __name__ == "__main__":
    ThreadingHTTPServer(("0.0.0.0", int(os.environ.get("CALLS_PORT") or 8000)), Handler).serve_forever()
