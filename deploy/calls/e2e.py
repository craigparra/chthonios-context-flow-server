"""Tests the example calls on a running server, as the flow player makes them, and removes what it stored.

    python3 -I deploy/calls/e2e.py http://127.0.0.1:18080/iac NAMESPACE

Run compose.yml and apply.sh first, for the same namespace. It takes about half a minute.
"""
import json
import sys
import time
import urllib.error
import urllib.request
import uuid

BASE, NAMESPACE = sys.argv[1].rstrip("/"), sys.argv[2]
CORE, FLOW = "iac.chthonios.org/v1", "flow.chthonios.org/v1"
LISTED = {"tag": "Listed", "value": {"check": "c1", "items": [
    {"tag": "Claim", "value": {"id": "claim-1"}}, {"tag": "Unit", "value": {"id": "unit-1"}}]}}


def http(method, path, body=None):
    request = urllib.request.Request(BASE + path, None if body is None else json.dumps(body).encode(),
                                     {"Content-Type": "application/json", "Accept": "application/json"}, method=method)
    try:
        with urllib.request.urlopen(request, timeout=60) as reply:
            return reply.status, reply.read().decode()
    except urllib.error.HTTPError as error:
        return error.code, error.read().decode()


def ask(producer, verb, given, node="check-corpus"):
    call = "call-" + uuid.uuid4().hex
    headers = {"x-chth-flow-call": call, "x-chth-flow-namespace": NAMESPACE, "x-chth-flow-flow": "corpus-check", "x-chth-flow-node": node}
    return call, *http("POST", f"/namespaces/{NAMESPACE}/Producer/{producer}/{verb}?apiVersion={CORE}", {"headers": headers, "body": given})


def stored(call, seconds=40):
    path = f"/namespaces/{NAMESPACE}/FlowAnswer/{call}?apiVersion={FLOW}"
    for _ in range(seconds * 2):
        status, text = http("GET", path)
        if status == 200:
            http("DELETE", path)
            return json.loads(text)["spec"]["flow"]
        time.sleep(0.5)
    sys.exit(f"FAIL: no FlowAnswer {call} after {seconds} seconds")


def times(call):
    """How often the service got a call."""
    return json.loads(ask("judge-now", "request", {"call": call}, node="asked")[2])


def check(label, ok, found):
    print(("PASS: " if ok else "FAIL: ") + label + ("" if ok else f"\n  found: {found}"))
    if not ok:
        sys.exit(1)


_, status, text = ask("judge-now", "request", {"corpus": "handbook"})
check("a reply comes at once", status == 200 and json.loads(text) == LISTED, (status, text))
down, status, text = ask("judge-now", "request", {"corpus": "down"})
check("a service that is down gives its reason, without its address", status == 500 and "The service answered 503." in text and "http" not in text, (status, text))
check("a service that is down is asked once", times(down) == 1, times(down))

# All at once, so that the slow service is waited for only a few times.
sent = {name: ask("judge-later", "send", {"corpus": name}) for name in ("handbook", "down", "silent", "garbled")}
check("a call that is answered later is taken at once", all(status == 200 for _, status, _ in sent.values()), sent)
answers = {name: stored(call) for name, (call, _, _) in sent.items()}
one = answers["handbook"]
check("a later reply is stored for its flow and its node",
      json.loads(one["reply"]) == LISTED and one["asked"] == "check-corpus" and one["answers"]["name"] == "corpus-check", one)
check("a later failure is stored as an error", answers["down"].get("error") == "The service answered 503.", answers["down"])
check("a later call is asked once, also when it fails", all(times(call) == 1 for call, _, _ in sent.values()), sent)
check("an empty reply is an error", answers["silent"].get("error") == "The service replied with nothing.", answers["silent"])
check("a reply that isn't JSON is stored as it came", answers["garbled"].get("reply") == 'He said "no"\nand hung up', answers["garbled"])
