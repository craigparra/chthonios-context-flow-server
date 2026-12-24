#!/usr/bin/env bash
# Tests the flow service through a Chthonios server, end to end, in about two minutes:
#
#   deploy/e2e.sh [base]          the base defaults to http://127.0.0.1:18080/iac, the demo stack
#
# It stores the example flows, the echo's proofs, the order and the label in a namespace of its own, flow-e2e, and deletes the namespace when
# it ends. It exits 1
# at the first thing that differs. It reads the service's log with Docker, so it runs on the machine that has the
# container, chthonios-agents-flow-1 or the one FLOW_CONTAINER names.
set -euo pipefail
cd "$(dirname "$0")/.."
base="${1:-http://127.0.0.1:18080/iac}"
container="${FLOW_CONTAINER:-chthonios-agents-flow-1}"
ns=flow-e2e
flow_api='apiVersion=flow.chthonios.org/v1'
statement_api='apiVersion=context.chthonios.org/v1'
work="$(mktemp -d "${TMPDIR:-/tmp}/flow-e2e.XXXXXX")"
since="$(date -u +%Y-%m-%dT%H:%M:%SZ)"

fail() { echo "FAIL: $*" >&2; exit 1; }
pass() { echo "ok: $*"; }
apply() { curl -sS --fail-with-body -o "$work/apply.txt" -X POST "$base/resources" -H 'Content-Type: application/yaml' --data-binary "@$1" || fail "apply $1: $(cat "$work/apply.txt")"; }
delete() { curl -sS -o /dev/null -X DELETE "$1"; }
checks() { docker logs --since "$since" "$container" 2>&1 | grep -c "checking $ns:" || true; }

# field NAME PATH: a value inside a FlowCheck's spec.flow, or "absent" when there is no FlowCheck.
field() {
  curl -sS "$base/namespaces/$ns/FlowCheck/$1?$flow_api" | python3 -c '
import json, sys
try:
    value = json.load(sys.stdin)["spec"]["flow"]
    for key in sys.argv[1].split("."):
        value = value[int(key)] if key.isdigit() else value[key]
    print(value)
except (KeyError, TypeError, IndexError, ValueError):
    print("absent")' "$2"
}

# becomes NAME STATUS: waits up to 20 seconds for a FlowCheck to have the status.
becomes() {
  local got=
  for _ in $(seq 40); do
    got="$(field "$1" status)"
    if [ "$got" = "$2" ]; then pass "$1 is $2"; return; fi
    sleep 0.5
  done
  fail "$1 is $got after 20 seconds, not $2"
}

# verb FLOW VERB BODY STATUS TEXT: the reply must have the HTTP status and hold the text.
verb() {
  local code
  code="$(curl -sS -o "$work/reply.txt" -w '%{http_code}' -X POST "$base/namespaces/$ns/Flow/$1/$2?$flow_api" -H 'Content-Type: application/json' -d "$3")"
  [ "$code" = "$4" ] && grep -qF -- "$5" "$work/reply.txt" || fail "$2 on $1 gave HTTP $code: $(cat "$work/reply.txt")"
  pass "$2 on $1: HTTP $4, $5"
}

# emitted NAME FIELD: a field of a FlowEmit's spec.flow, or "absent".
emitted() {
  curl -sS "$base/namespaces/$ns/FlowEmit/$1?$flow_api" | python3 -c '
import json, sys
try:
    print(json.load(sys.stdin)["spec"]["flow"][sys.argv[1]])
except (KeyError, TypeError, ValueError):
    print("absent")' "$2"
}

# Deletes the namespace and everything in it.
clean() { delete "$base/namespaces/$ns?limit=500"; }
trap 'clean; rm -rf "$work"' EXIT

curl -sS -o /dev/null "$base/kinds/Namespace?limit=1" || fail "no Chthonios server at $base"
clean
python3 - "$ns" > "$work/flows.yaml" <<'PY'
import json, sys
sys.path[:0] = ["service", "service/tests"]
from fake_client import example, stored
ns = {"apiVersion": "iac.chthonios.org/v1", "kind": "Namespace", "metadata": {"name": sys.argv[1]}, "spec": {}}
print("\n---\n".join(json.dumps(d, ensure_ascii=False) for d in [ns] + stored(example(), sys.argv[1])))
PY
python3 -I tools/flow_store.py examples/fading-echo.json --namespace "$ns" > "$work/echo.yaml"
python3 -I tools/flow_store.py examples/fading-echo.json --namespace "$ns" --proofs examples/fading-echo.proofs.json \
  | grep '"kind": "Proof"' > "$work/proofs.jsonl"
[ "$(wc -l < "$work/proofs.jsonl")" -eq 3 ] || fail "the echo should have three proofs"
awk 'NR > 1 { print "---" } { print }' "$work/proofs.jsonl" > "$work/proofs.yaml"
python3 -I tools/flow_store.py examples/order.json --namespace "$ns" --proofs examples/order.proofs.json > "$work/order.yaml"
python3 -I tools/flow_store.py examples/label.json --namespace "$ns" --proofs examples/label.proofs.json > "$work/label.yaml"

# What fade promises, as the echo's file writes it.
ensures='length(e.lines) == length(filter(in.words, w => 0 < size(w)))'

# proof NAME TACTICS: stores a proof of ensures:fade in echo-words.
proof() {
  python3 -I -c '
import json, sys
print(json.dumps({"apiVersion": "flow.chthonios.org/v1", "kind": "Proof", "metadata": {"name": sys.argv[2], "namespace": sys.argv[1]},
                  "spec": {"flow": {"proves": {"apiVersion": "flow.chthonios.org/v1", "kind": "Flow", "name": "echo-words"},
                                    "obligation": "ensures:fade", "lean": sys.argv[3]}}}))' "$ns" "$1" "$2" > "$work/proof.yaml"
  apply "$work/proof.yaml"
}

# settles TEXT: waits up to 30 seconds for ensures:fade in echo-words, as stored, to hold the text.
settles() {
  local got=
  for _ in $(seq 60); do
    got="$(field echo-words-check obligations.1)"
    case "$got" in *"$1"*) pass "ensures:fade: $1"; return ;; esac
    sleep 0.5
  done
  fail "ensures:fade is ${got:0:600} after 30 seconds, without: $1"
}
sleep 3  # so that the deletes above aren't counted below
since="$(date -u +%Y-%m-%dT%H:%M:%SZ)"

apply "$work/flows.yaml"
becomes corpus-check-check sound
becomes check-item-check sound
[ "$(checks)" = 1 ] || fail "$(checks) checks for one burst of writes, not 1"
pass "one check for $(grep -c '"kind"' "$work/flows.yaml") documents"
sleep 10
[ "$(checks)" = 1 ] || fail "the service checked again after its own writes"
pass "ten quiet seconds after the service's own writes"

for end in from to; do delete "$base/namespaces/$ns/Statement/corpus-check-listing-failed-$end?$statement_api"; done
becomes corpus-check-check unsound
[ "$(field corpus-check-check faults.0.subject)" = check-corpus ] || fail "the fault's subject is $(field corpus-check-check faults.0.subject)"
case "$(field corpus-check-check faults.0.message)" in *Failed*) ;; *) fail "the fault is: $(field corpus-check-check faults.0.message)" ;; esac
pass "its fault: $(field corpus-check-check faults.0.message)"
verb corpus-check run '{"input":{"corpus":"handbook"}}' 400 'has faults'
apply "$work/flows.yaml"
becomes corpus-check-check sound

verb corpus-check check '{}' 200 '"status":"sound"'
verb check-item step '{"node":"route-item","input":{"tag":"Claim","value":{"id":"claim-1"}}}' 200 '"edge":"to-claim"'
verb corpus-check step '{"node":"check-completion","input":{"from":{"check":"c1","items":[]},"results":[null]}}' 200 '"waiting":"check-completion"'
verb corpus-check run "{\"input\":$(cat examples/input.json)}" 200 '"handedOff":"report"'
verb corpus-check run "{\"input\":$(cat examples/input.json),\"answers\":$(cat examples/answers.json)}" 200 '"handedOff":"report-failure"'
verb corpus-check judge "{\"node\":\"summarise-check\",\"input\":$(cat examples/requests/summarise-check-in.json),\"output\":$(cat examples/requests/summarise-check-out.json)}" 200 '"ok":true'
verb corpus-check judge '{"node":"summarise-check","input":{"name":"c1-final"},"output":{"tag":"Summary","value":{"passed":2}}}' 200 'the field failed is missing'
verb check-item step '{"input":{}}' 400 "required property 'node' not found"
verb check-item step '{"node":"check-claim","input":{"id":"claim-1"}}' 400 "isn't a function"
verb check-item step '{"node":"route-item","input":{"tag":"Claim","value":{}}}' 400 'the field id is missing'
verb ghost check '{}' 404 'ghost'

# Proofs. The echo is two flows: echo-text splits a text and runs echo-words. Both are open until their proofs are
# stored, and a proof counts only while it checks.
apply "$work/echo.yaml"
becomes echo-words-check open
settles "'status': 'open'"
[ "$(field echo-words-check obligations.0.by)" = auto ] || fail "the guards are settled by $(field echo-words-check obligations.0.by)"
pass "the echo's guards are proved by flow_auto"
becomes echo-text-check open
# An open flow isn't emitted unless that is asked for, and a refusal keeps no record.
verb echo-text emit '{"binding":{"package":"fading_echo"}}' 400 'is open'
[ "$(emitted echo-text-fading_echo verdict)" = absent ] || fail "a refused emit kept a record"
apply "$work/proofs.yaml"
becomes echo-words-check sound
becomes echo-text-check sound
settles "'by': {'proof': 'fade-says-each-word-once'}"
[ "$(field echo-text-check obligations.0.by)" = "{'proof': 'join-undoes-split'}" ] \
  || fail "that join undoes split is settled by $(field echo-text-check obligations.0.by)"
pass "echo-text's promise is proved from the theorem that join undoes split"
verb echo-words run "{\"input\":$(cat examples/fading-echo-in.json)}" 200 'one two three\none two\none'
# A text keeps its repeated delimiter on every line.
verb echo-text run "{\"input\":$(cat examples/echo-text-in.json)}" 200 'one  two three\none  two\none'
verb echo-text run '{"input":{"text":",a,,b","delimiter":","}}' 200 ',a,,b\n,a'

# The emit. The verb replies with the package and keeps a record of it. The toolkit's command writes the folder, and
# the package's own tests pass with the image's Python.
verb echo-text emit '{}' 400 "required property 'binding' not found"
verb echo-text emit '{"binding":{"package":"fading_echo"}}' 200 '"verdict":"sound"'
[ "$(emitted echo-text-fading_echo graph)" = "$(field echo-text-check graph)" ] \
  || fail "the record's graph is $(emitted echo-text-fading_echo graph), and the check's is $(field echo-text-check graph)"
pass "the emit record and the check name the graph alike: $(emitted echo-text-fading_echo graph)"
chth="${CHTH_CTX:-node ../chthonios-context-agents/bin/cli.js}"
$chth flow emit echo-text --base "$base" --namespace "$ns" --package fading_echo --out "$work/echo" > "$work/emit.json" \
  || fail "chth-ctx flow emit: $(cat "$work/emit.json")"
grep -q '"written": 17' "$work/emit.json" || fail "the first emit wrote: $(cat "$work/emit.json")"
[ "$(shasum -a 256 "$work/echo/flow-manifest.json" | cut -d' ' -f1)" = "$(emitted echo-text-fading_echo output)" ] \
  || fail "the folder's manifest isn't the record's output"
pass "the folder is the emit the record names"
$chth flow emit echo-text --base "$base" --namespace "$ns" --package fading_echo --out "$work/echo" > "$work/emit.json"
grep -q '"written": 0' "$work/emit.json" || fail "a second emit wrote: $(cat "$work/emit.json")"
pass "a second emit writes nothing"
docker run --rm -v "$work/echo:/p:ro" -w /p --entrypoint python "${FLOW_IMAGE:-chthonios/context-flow-server:local}" \
  -B -m unittest discover -s tests > "$work/tests.txt" 2>&1 || fail "the emitted package's tests: $(tail -5 "$work/tests.txt")"
pass "the emitted package's tests: $(tail -1 "$work/tests.txt")"

delete "$base/namespaces/$ns/Proof/fade-says-each-word-once?$flow_api"
becomes echo-words-check open
proof a-wrong-one 'intro i o hi hg
flow_eval'
settles "'proof': 'a-wrong-one'"
[ "$(field echo-words-check status)" = open ] || fail "a proof that doesn't finish made the echo $(field echo-words-check status)"
proof a-wrong-one 'sorry'
settles 'the proof uses sorry'
proof a-wrong-one 'run_tac (pure ())
flow_auto'
settles 'run_tac'
proof a-wrong-one 'native_decide'
settles 'native_decide'
[ "$(field echo-words-check status)" = open ] || fail "a proof that cheats made the echo $(field echo-words-check status)"
pass "no proof that fails or cheats closes the obligation"

# A good proof stops counting when the flow it was written for changes.
apply "$work/proofs.yaml"
becomes echo-words-check sound
settles "'by': {'proof': 'fade-says-each-word-once'}"
# First a change the search can't refute: the proof is tried against the new statement, and fails.
sed "s/$ensures/length(e.lines) < 50/" "$work/echo.yaml" > "$work/echo-stale.yaml"
cmp -s "$work/echo.yaml" "$work/echo-stale.yaml" && fail "the echo's ensures isn't what this script changes"
apply "$work/echo-stale.yaml"
becomes echo-words-check open
settles 'Did not find an occurrence of the pattern'
proof a-wrong-one 'as_aux_lemma => sorry'
settles 'sorryAx'
[ "$(field echo-words-check status)" = open ] || fail "a sorry inside a lemma made the echo $(field echo-words-check status)"
pass "a sorry inside a lemma proves nothing"
# Then one it can.
sed "s/$ensures/$ensures + 1/" "$work/echo.yaml" > "$work/echo-changed.yaml"
cmp -s "$work/echo.yaml" "$work/echo-changed.yaml" && fail "the echo's ensures isn't what this script changes"
apply "$work/echo-changed.yaml"
becomes echo-words-check unsound
settles "'status': 'refuted'"
apply "$work/echo.yaml"
becomes echo-words-check sound

# The types. The order's node takes a Uuid, an Instant, decimals and sized integers and gives a Decimal, a Date and a
# Map. Its promise is proved by a stored proof.
apply "$work/order.yaml"
becomes order-total-check sound
[ "$(field order-total-check obligations.0.by)" = "{'proof': 'due-not-before-placed-and-units-within-lines'}" ] \
  || fail "the order's promise is settled by $(field order-total-check obligations.0.by)"
pass "the order's promise is proved by its stored proof"
verb order-total run "{\"input\":$(cat examples/order-in.json)}" 200 '"total":"17.52"'
verb order-total run "{\"input\":$(cat examples/order-in.json)}" 200 '"due":"2027-01-23"'
verb order-total run "{\"input\":$(cat examples/order-in.json)}" 200 '"pen":5'
verb order-total run '{"input":{"id":"123e4567-e89b-12d3-a456-426614174000","placed":"2026-12-23T00:00:00Z","lines":[],"terms":0}}' 200 '"handedOff":"empty-order"'
verb order-total run '{"input":{"id":"not-a-uuid","placed":"2026-12-23T00:00:00Z","lines":[],"terms":0}}' 400 'Uuid'
verb order-total run '{"input":{"id":"123e4567-e89b-12d3-a456-426614174000","placed":"2026-12-23T00:00:00Z","lines":[],"terms":256}}' 400 'UInt8'

# The provided interfaces. The label's node calls hash.sha256 and regex.matches. Its promise is proved from the
# hash's contract, and the check says so. A run or a step needs their answers, and names the one it lacks.
apply "$work/label.yaml"
becomes label-file-check sound
[ "$(field label-file-check obligations.0.by)" = "{'proof': 'key-is-64-characters'}" ] \
  || fail "the label's promise is settled by $(field label-file-check obligations.0.by)"
[ "$(field label-file-check obligations.0.assumes.0.interface): $(field label-file-check obligations.0.assumes.0.ensures)" = "hash.sha256: size(out) == 32" ] \
  || fail "the label's promise assumes $(field label-file-check obligations.0.assumes)"
pass "the label's promise is proved from the hash's contract, which the check names"
label_in="$(cat examples/label-in.json)"
label_answers="$(cat examples/label-answers.json)"
verb label-file run "{\"input\":$label_in}" 200 '"unanswered":"hash.sha256"'
verb label-file run "{\"input\":$label_in,\"answers\":$label_answers}" 200 '"key":"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"'
verb label-file run "{\"input\":$label_in,\"answers\":$label_answers}" 200 '"image":true'
verb label-file step "{\"node\":\"label\",\"input\":$label_in,\"answers\":$label_answers}" 200 '"ended":"label"'
verb label-file step "{\"node\":\"label\",\"input\":$label_in}" 200 '"output":null'
verb label-file run "{\"input\":$label_in,\"answers\":{\"hash.sha256\":[{\"in\":{\"data\":\"YWJj\"},\"out\":\"AA==\"}]}}" 400 'contract'

delete "$base/namespaces/$ns/Flow/corpus-check?$flow_api"
becomes corpus-check-check absent
echo "all passed"
