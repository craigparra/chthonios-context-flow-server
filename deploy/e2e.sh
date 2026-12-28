#!/usr/bin/env bash
# Tests the flow service through a Chthonios server, end to end, in about five minutes:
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

# becomes NAME STATUS: waits up to 3 minutes for a FlowCheck to have the status. A check of four flows with proofs
# takes about 20 seconds, and over 40 on a busy machine.
becomes() {
  local got=
  for _ in $(seq 360); do
    got="$(field "$1" status)"
    if [ "$got" = "$2" ]; then pass "$1 is $2"; return; fi
    sleep 0.5
  done
  fail "$1 is $got after 3 minutes, not $2"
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

# asks BINDING BODY TEXT: the Binding's check verb replies 200 and holds the text. The reply is kept for `asked`.
bind_api='apiVersion=flow-bind.chthonios.org/v1'
asks() {
  local code
  code="$(curl -sS -o "$work/asked.json" -w '%{http_code}' -X POST "$base/namespaces/$ns/Binding/$1/check?$bind_api" -H 'Content-Type: application/json' -d "$2")"
  [ "$code" = 200 ] && grep -qF -- "$3" "$work/asked.json" || fail "check on the binding $1 gave HTTP $code: $(cat "$work/asked.json")"
  pass "check on the binding $1: $3"
}
# asked FIELD: a field of the last reply to `asks`, or of the last reply to `verb` with `replied`.
asked() { python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1])).get(sys.argv[2], "absent"))' "$work/asked.json" "$1"; }
replied() { python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1])).get(sys.argv[2], "absent"))' "$work/reply.txt" "$1"; }
# only KIND...: from documents one to a line, those of the kinds, as YAML.
only() { grep -E "\"kind\": \"($(IFS='|'; echo "$*"))\"" | awk 'NR > 1 { print "---" } { print }'; }

# Deletes the namespace and everything in it, and the namespace of the direction this script makes.
directions_ns=flow-bind-e2e
# It also deletes the requests the delivery section wrote, and their results.
clean() {
  delete "$base/namespaces/$ns?limit=500"; delete "$base/namespaces/$directions_ns?limit=500"
  for r in "$work"/request-*.json; do
    [ -e "$r" ] || continue
    r="$(basename "${r%.result.json}" .json)"
    delete "$base/namespaces/context-requests/Event/$r?apiVersion=iac.chthonios.org/v1"
    delete "$base/namespaces/context-requests/Event/result-$r?apiVersion=iac.chthonios.org/v1"
  done
}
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
python3 -I tools/flow_store.py examples/fading-echo.json --namespace "$ns" --binding examples/bindings/fading-echo.json \
  --binding examples/bindings/js/fading-echo.json --binding examples/bindings/java/fading-echo.json \
  --binding examples/bindings/rs/fading-echo.json > "$work/echo.yaml"
python3 -I tools/flow_store.py examples/zones.json --namespace "$ns" --binding examples/bindings/zones.json \
  --binding examples/bindings/zones-later.json > "$work/zones.yaml"
python3 -I tools/flow_store.py examples/corpus-check.json --namespace "$ns" --binding examples/bindings/corpus-check.json \
  --describe check-claim-examples=examples/examples/check-claim.txt \
  | only Profile Binding Examples > "$work/corpus-binding.yaml"
# A binding whose profile isn't stored, one with a direction of this script's own, and that direction three ways.
python3 -I - "$ns" "$directions_ns" "$work" <<'PY'
import json, sys
ns, dns, work = sys.argv[1:]
docs = [json.loads(line) for line in open(f"{work}/corpus-binding.yaml") if line.startswith("{")]
binding = next(d for d in docs if d["kind"] == "Binding")
def write(name, *docs):
    open(f"{work}/{name}.yaml", "w").write("\n---\n".join(json.dumps(d, ensure_ascii=False) for d in docs) + "\n")
orphan = json.loads(json.dumps(binding))
orphan["metadata"]["name"] = "orphan"
orphan["spec"]["flow-bind"]["profile"]["name"] = "no-such-profile"
write("orphan", orphan)
# Two profiles of another language that the server must refuse: with a field it has no direction for, and with another's language.
def direction(namespace, name):
    return {"apiVersion": "flow-bind.chthonios.org/v1", "kind": "Direction", "namespace": namespace, "name": name}
def javascript(name, **more):
    fields = {"language": direction("flow-bind-js", "node-22"), "component": direction("flow-bind", "library"), **more}
    return {"apiVersion": "flow-bind-js.chthonios.org/v1", "kind": "Profile", "metadata": {"name": name, "namespace": ns},
            "spec": {"flow-bind-js": fields}}
write("javascript-with-naming", javascript("javascript-named", naming=direction("flow-bind-py", "pep-8")))
write("javascript-of-python", javascript("javascript-of-python", language=direction("flow-bind-py", "python-3-12")))
odd = json.loads(json.dumps(binding))
odd["metadata"]["name"] = "with-odd"
odd["spec"]["flow-bind"]["bodies"]["summarise-check"].append(
    {"apiVersion": "flow-bind.chthonios.org/v1", "kind": "Direction", "namespace": dns, "name": "odd"})
write("with-odd", odd)
def direction(mode):
    return {"apiVersion": "flow-bind.chthonios.org/v1", "kind": "Direction", "metadata": {"name": "odd", "namespace": dns},
            "spec": {"rdfs": {"label": "odd", "comment": "Say \"hi\", then a \\ and \"\"\" and\na second line, é ☃."},
                     "flow-bind": {"slot": "body", "mode": mode}}}
write("odd-instructed", {"apiVersion": "iac.chthonios.org/v1", "kind": "Namespace", "metadata": {"name": dns}, "spec": {}}, direction("instructed"))
write("odd-determined", direction("determined"))
old = {"apiVersion": "flow.chthonios.org/v1", "kind": "FlowEmit", "metadata": {"name": "echo-text-fading_echo", "namespace": ns},
       "spec": {"flow": {"emits": {"apiVersion": "flow.chthonios.org/v1", "kind": "Flow", "name": "echo-text"},
                         "binding": {"language": "python", "component": "library", "package": "fading_echo"},
                         "graph": "0" * 64, "output": "0" * 64, "generator": "0.2.0", "verdict": "sound"}}}
write("old-record", old)
# The echo's binding has a command. Three more of it: with a profile that has no command direction, with a command of
# two operations, and with a quiet handoff that is an ending.
echo = [json.loads(line) for line in open(f"{work}/echo.yaml") if line.startswith("{")]
command = next(d for d in echo if d["kind"] == "Binding")
def another(name):
    copy = json.loads(json.dumps(command))
    copy["metadata"]["name"] = name
    return copy, copy["spec"]["flow-bind"]["interfaces"][0]["operations"]
plain = json.loads(json.dumps(next(d for d in echo if d["kind"] == "Profile")))
plain["metadata"]["name"] = "python-no-command"
del plain["spec"]["flow-bind-py"]["command"]
bare, _ = another("command-no-direction")
bare["spec"]["flow-bind"]["profile"]["name"] = "python-no-command"
write("command-no-direction", plain, bare)
two, operations = another("command-of-two")
operations.append(json.loads(json.dumps(operations[0])))
write("command-of-two", two)
loud, operations = another("quiet-an-ending")
operations[0]["quiet"] = ["echo-words/join"]
write("quiet-an-ending", loud)
# The echo's binding has an API too. Two more of it: with a profile that has no api direction, and with one flow twice.
bare_profile = json.loads(json.dumps(next(d for d in echo if d["kind"] == "Profile")))
bare_profile["metadata"]["name"] = "python-no-api"
del bare_profile["spec"]["flow-bind-py"]["api"]
unbuilt, _ = another("api-no-direction")
unbuilt["spec"]["flow-bind"]["profile"]["name"] = "python-no-api"
write("api-no-direction", bare_profile, unbuilt)
twice, _ = another("api-flow-twice")
served = twice["spec"]["flow-bind"]["interfaces"][1]["operations"]
served.append(json.loads(json.dumps(served[0])))
write("api-flow-twice", twice)
PY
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

# settles TEXT: waits up to 3 minutes for ensures:fade in echo-words, as stored, to hold the text.
settles() {
  local got=
  for _ in $(seq 360); do
    got="$(field echo-words-check obligations.1)"
    case "$got" in *"$1"*) pass "ensures:fade: $1"; return ;; esac
    sleep 0.5
  done
  fail "ensures:fade is ${got:0:600} after 3 minutes, without: $1"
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
verb corpus-check outline '{}' 200 '"gathers":"split"'
verb corpus-check trace "{\"input\":$(cat examples/input.json)}" 200 '"key":"corpus-check/check-corpus"'
# The example it offers, given back as the answer, leaves one answer pending for each element.
python3 -I - "$work/reply.txt" > "$work/trace.json" <<'PY'
import json, sys
asked = json.load(open(sys.argv[1]))["pending"][0]
print(json.dumps({"input": asked["in"], "answers": {asked["key"]: [{"in": asked["in"], "out": asked["examples"][0]}]}}))
PY
verb corpus-check trace "$(cat "$work/trace.json")" 200 '"rest":{"waiting":"check-completion"}'
python3 -I - "$work/reply.txt" <<'PY' || fail "the pending answers: $(cat "$work/reply.txt")"
import json, sys
found = [(p["key"], p["visits"]) for p in json.load(open(sys.argv[1]))["pending"]]
sys.exit(found != [("check-item/check-claim", ["0#0/1"]), ("check-item/check-unit", ["0#1/1"])])
PY
pass "trace on corpus-check: two answers pending at once"
verb corpus-check trace '{"input":{}}' 400 'corpus is missing'
verb corpus-check trace '{}' 400 "required property 'input' not found"
verb check-item step '{"input":{}}' 400 "required property 'node' not found"
verb check-item step '{"node":"check-claim","input":{"id":"claim-1"}}' 400 "isn't a function"
verb check-item step '{"node":"route-item","input":{"tag":"Claim","value":{}}}' 400 'the field id is missing'
verb ghost check '{}' 404 'ghost'

# Bindings. A stored Binding says what a flow is emitted as. The corpus check has four nodes that someone writes, and
# its binding gives their authors directions. Storing a binding starts no check.
before="$(checks)"
apply "$work/corpus-binding.yaml"
asks corpus-check-python '{}' '"emits":true'
[ "$(asked current)" = False ] || fail "a binding that was never emitted is current"
[ "$(asked flow) $(asked record)" = "corpus-check corpus-check-python" ] || fail "the check names $(asked flow) and $(asked record)"
[ "$(emitted corpus-check-python graph)" = absent ] || fail "a check of a binding kept a record"
pass "a check of a binding stores nothing"
# A profile that isn't stored is named, by the emit and by the check.
apply "$work/orphan.yaml"
verb corpus-check emit '{"binding":"orphan"}' 400 'no-such-profile'
asks orphan '{}' '"emits":false'
# A profile of a language whose vocabulary the server doesn't have is named too. Chthonios answers that read with a 400.
sed -e 's/"name": "orphan"/"name": "foreign"/' -e 's|"flow-bind-py.chthonios.org/v1", "kind": "Profile"|"flow-bind-e2e.chthonios.org/v1", "kind": "Profile"|' \
  "$work/orphan.yaml" > "$work/foreign.yaml"
grep -q 'flow-bind-e2e.chthonios.org/v1' "$work/foreign.yaml" || fail "the script didn't write a binding of another language"
apply "$work/foreign.yaml"
verb corpus-check emit '{"binding":"foreign"}' 400 'flow-bind-e2e.chthonios.org/v1'
asks foreign '{}' '"emits":false'
# A binding's name is a name: one that ends in a new line isn't looked for.
verb corpus-check emit '{"binding":"orphan\n"}' 400 'must be the name of a Binding'
grep -qF 'no-such-profile' "$work/asked.json" || fail "the check doesn't name the profile: $(cat "$work/asked.json")"
# The server refuses a profile of another language that names what isn't its own.
for refused in javascript-with-naming javascript-of-python; do
  code="$(curl -sS -o "$work/apply.txt" -w '%{http_code}' -X POST "$base/resources" -H 'Content-Type: application/yaml' --data-binary "@$work/$refused.yaml")"
  [ "$code" != 200 ] || fail "the server kept the profile $refused"
done
pass "a profile of another language that names what isn't its own is refused when it is written"
# A direction of this script's own. As it is stored, it is an instruction, and its text reaches the package as written.
apply "$work/odd-instructed.yaml"
apply "$work/with-odd.yaml"
verb corpus-check emit '{"binding":"with-odd"}' 200 'flow-bind-e2e:odd'
python3 -I - "$work/reply.txt" <<'PY' || fail "the direction's text didn't reach flow-directions.json as it was written"
import json, sys
files = {f["path"]: f["content"] for f in json.load(open(sys.argv[1]))["files"]}
told = json.loads(files["flow-directions.json"])
node = next(b for b in told["bodies"] if b["node"] == "summarise-check")
assert [d["term"] for d in node["directions"]] == ["flow-bind-py:standard-library-only", "flow-bind-py:idempotent", "flow-bind-e2e:odd"], node
assert node["directions"][-1]["comment"] == 'Say "hi", then a \\ and """ and\na second line, é ☃.', node["directions"][-1]
compile(files["src/corpus_check/bodies/corpus_check/summarise_check.py"], "summarise_check.py", "exec")
PY
pass "an instructed direction reaches flow-directions.json as written, and the stub is still Python"
# Changed on the server so that it no longer fits the generator: the program refuses it by name, and the check says so.
apply "$work/odd-determined.yaml"
verb corpus-check emit '{"binding":"with-odd"}' 400 'flow-bind-e2e:odd'
asks with-odd '{}' '"emits":false'
grep -qF 'flow-bind-e2e:odd' "$work/asked.json" || fail "the check doesn't name the direction: $(cat "$work/asked.json")"
delete "$base/namespaces/$directions_ns/Direction/odd?$bind_api"
verb corpus-check emit '{"binding":"with-odd"}' 400 'flow-bind-e2e/odd'
# A binding is of one flow, and a binding that isn't stored is a 404.
verb check-item emit '{"binding":"corpus-check-python"}' 400 'binds the flow corpus-check'
verb corpus-check emit '{"binding":"no-such-binding"}' 400 'no Binding is called no-such-binding'
sleep 5
[ "$(checks)" = "$before" ] || fail "writes of bindings, profiles, directions and examples started $(( $(checks) - before )) checks"
pass "writes of bindings, profiles, directions and examples start no check"

# Proofs. The echo is two flows: echo-text splits a text and runs echo-words. Both are open until their proofs are
# stored, and a proof counts only while it checks.
apply "$work/echo.yaml"
becomes echo-words-check open
settles "'status': 'open'"
[ "$(field echo-words-check obligations.0.by)" = auto ] || fail "the guards are settled by $(field echo-words-check obligations.0.by)"
pass "the echo's guards are proved by flow_auto"
becomes echo-text-check open
# An open flow isn't emitted unless that is asked for, and a refusal keeps no record.
verb echo-text emit '{"binding":"echo-python"}' 400 'is open'
[ "$(emitted echo-python verdict)" = absent ] || fail "a refused emit kept a record"
asks echo-python '{}' '"emits":false'
grep -qF 'is open' "$work/asked.json" || fail "the check doesn't say the flow is open: $(cat "$work/asked.json")"
asks echo-python '{"allowOpen":true}' '"verdict":"open"'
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
# What plan 2c took: a binding as an object, and a record that holds three words. The server refuses both.
verb echo-text emit '{"binding":{"package":"fading_echo"}}' 400 'string expected'
code="$(curl -sS -o "$work/apply.txt" -w '%{http_code}' -X POST "$base/resources" -H 'Content-Type: application/yaml' --data-binary "@$work/old-record.yaml")"
[ "$code" != 200 ] && [ "$(emitted echo-text-fading_echo graph)" = absent ] || fail "the server kept a record of the old shape: HTTP $code"
pass "a record of the old shape is refused when it is written"
asks echo-python '{}' '"emits":true'
[ "$(asked current)" = False ] || fail "a binding that was never emitted is current"
verb echo-text emit '{"binding":"echo-python"}' 200 '"verdict":"sound"'
[ "$(replied record)" = echo-python ] || fail "the record is $(replied record)"
[ "$(emitted echo-python graph)" = "$(field echo-text-check graph)" ] \
  || fail "the record's graph is $(emitted echo-python graph), and the check's is $(field echo-text-check graph)"
pass "the emit record and the check name the graph alike: $(emitted echo-python graph)"
[ "$(emitted echo-python bindingDigest)" = "$(replied bindingDigest)" ] && [ "$(emitted echo-python package)" = fading_echo ] \
  || fail "the record holds $(emitted echo-python bindingDigest) and $(emitted echo-python package)"
[ "$(emitted echo-python binding)" = "{'apiVersion': 'flow-bind.chthonios.org/v1', 'kind': 'Binding', 'name': 'echo-python'}" ] \
  || fail "the record's binding is $(emitted echo-python binding)"
pass "the record refers to its binding and holds the binding's digest: $(emitted echo-python bindingDigest)"
asks echo-python '{}' '"current":true'
# Names ignore case: the same flow and binding, written otherwise, are the same record.
verb Echo-Text emit '{"binding":"ECHO-Python"}' 200 '"record":"echo-python"'
asks Echo-PYTHON '{}' '"current":true'
[ "$(curl -sS "$base/namespaces/$ns/FlowEmit?$flow_api&limit=50" | python3 -I -c 'import json, sys; print(sorted(i["metadata"]["name"] for i in json.load(sys.stdin)["spec"]["items"]))')" = "['echo-python', 'with-odd']" ] \
  || fail "the records are $(curl -sS "$base/namespaces/$ns/FlowEmit?$flow_api&limit=50" | head -c 600)"
pass "one record for each binding that was emitted"
verb echo-words emit '{"binding":"echo-python"}' 400 'binds the flow echo-text'
chth="${CHTH_CTX:-node ../chthonios-context-agents/bin/cli.js}"
$chth flow emit echo-text --base "$base" --namespace "$ns" --binding echo-python --out "$work/echo" > "$work/emit.json" \
  || fail "chth-ctx flow emit: $(cat "$work/emit.json")"
grep -q '"written": 28' "$work/emit.json" || fail "the first emit wrote: $(cat "$work/emit.json")"
[ "$(shasum -a 256 "$work/echo/flow-manifest.json" | cut -d' ' -f1)" = "$(emitted echo-python output)" ] \
  || fail "the folder's manifest isn't the record's output"
pass "the folder is the emit the record names"
# The stored graph has another digest than the example file, which holds the same flows in another order. The binding
# is the same one: a Binding stored and exported says what its file says.
digest_of() { python3 -I -c 'import json, sys; print(json.load(open(sys.argv[1]))["bindingDigest"])' "$1/flow-manifest.json"; }
[ "$(digest_of "$work/echo")" = "$(digest_of examples/emitted/fading-echo)" ] && [ "$(digest_of "$work/echo")" = "$(emitted echo-python bindingDigest)" ] \
  || fail "the stored binding's digest is $(digest_of "$work/echo"), and its file's is $(digest_of examples/emitted/fading-echo)"
pass "a stored binding says what its file says: $(digest_of "$work/echo")"
$chth flow emit echo-text --base "$base" --namespace "$ns" --binding echo-python --out "$work/echo" > "$work/emit.json"
grep -q '"written": 0' "$work/emit.json" || fail "a second emit wrote: $(cat "$work/emit.json")"
pass "a second emit writes nothing"
# The same stored flow in each other language: its binding names the language, and the package is that language's.
for language in "javascript package.json" "java pom.xml" "rust Cargo.toml"; do
  set -- $language
  $chth flow emit echo-text --base "$base" --namespace "$ns" --binding "echo-$1" --out "$work/echo-$1" > "$work/emit-$1.json" \
    || fail "chth-ctx flow emit in $1: $(cat "$work/emit-$1.json")"
  [ -f "$work/echo-$1/$2" ] || fail "the $1 package has no $2: $(ls "$work/echo-$1")"
  [ -z "$(find "$work/echo-$1" -name '*.py')" ] || fail "the $1 package holds Python"
  [ "$(shasum -a 256 "$work/echo-$1/flow-manifest.json" | cut -d' ' -f1)" = "$(emitted "echo-$1" output)" ] \
    || fail "the $1 folder's manifest isn't the record's output"
  [ "$(digest_of "$work/echo-$1")" = "$(emitted "echo-$1" bindingDigest)" ] || fail "the $1 record names another binding"
  pass "echo-text emitted as $1: $2, and a record of its own"
done
# The JavaScript package needs nothing installed, so its own tests run here.
(cd "$work/echo-javascript" && node --test > "$work/node-test.txt" 2>&1) || fail "the JavaScript echo's tests: $(tail -20 "$work/node-test.txt")"
pass "the JavaScript echo passes its own tests: $(grep -E 'pass [0-9]+' "$work/node-test.txt" | tr -d '#ℹ ' )"
# Its command is a layer over that library, as Python's is: the same words give the same echo.
[ "$(cd "$work/echo-javascript" && node bin/fading-echo.js --separator ', ' 'hello there world')" = "hello there world, hello there, hello" ] \
  || fail "the JavaScript echo's command said: $(cd "$work/echo-javascript" && node bin/fading-echo.js --separator ', ' 'hello there world' 2>&1)"
code=0; (cd "$work/echo-javascript" && node bin/fading-echo.js --no-such-switch-as-this > /dev/null 2>&1) || code=$?
[ "$code" -eq 2 ] || fail "the JavaScript echo's command took a switch it hasn't"
pass "the JavaScript echo's command says the echo, and refuses a switch it hasn't"
# Java's and Rust's bindings name a command and an API, so each package holds both layers and the description.
[ -f "$work/echo-java/src/main/java/flows/fadingecho/cli/Cli.java" ] && [ -n "$(find "$work/echo-java/src/main" -name openapi.json)" ] \
  && [ -n "$(find "$work/echo-java/src/main" -name '*AutoConfiguration.java')" ] || fail "the Java echo lacks its command, its starter or its description: $(find "$work/echo-java/src/main" -type f | head -40)"
[ -f "$work/echo-rust/src/cli.rs" ] && [ -f "$work/echo-rust/src/api.rs" ] && [ -n "$(find "$work/echo-rust" -name openapi.json)" ] \
  || fail "the Rust echo lacks its command, its router or its description: $(find "$work/echo-rust" -type f | head -40)"
pass "the Java and Rust echoes hold a command, an API and its description"

# The examples a binding names judge what someone writes for a node. The corpus check's binding names eight for
# check-claim, and `flow judge` runs them in the language's image. A stub is refused, a right body is accepted, and one
# broken on purpose is refused.
judges() { # VERDICT EXIT PASSED WHAT
  local code=0
  $chth flow judge "$work/judged" > "$work/judge.json" 2> "$work/judge.txt" || code=$?
  [ "$code" = "$2" ] || fail "flow judge on $4 exited $code: $(cat "$work/judge.json" "$work/judge.txt")"
  python3 -I - "$work/judge.json" "$1" "$3" <<'PY' || fail "flow judge on $4: $(cat "$work/judge.json")"
import json, sys
found, verdict, passed = json.load(open(sys.argv[1])), sys.argv[2], int(sys.argv[3])
assert found["verdict"] == verdict and found["gate"] == "passed", found
assert found["examples"]["of"] == 8 and found["examples"]["passed"] == passed, found
assert (found["mutation"] is not None) == (verdict == "accepted"), found
assert verdict != "accepted" or found["mutation"]["breaks"] > 0, found
PY
  pass "flow judge on $4: $1, $3 of 8 examples"
}
$chth flow emit corpus-check --base "$base" --namespace "$ns" --binding corpus-check-python --out "$work/judged" > "$work/emit.json" \
  || fail "chth-ctx flow emit corpus-check: $(cat "$work/emit.json")"
body="$work/judged/src/corpus_check/bodies/check_item/check_claim.py"
judges refused 1 0 "a body that isn't written"
cp examples/bodies/py/check_claim.py "$body"
judges accepted 0 8 "a right body"
sed 's/% 3/% 2/' examples/bodies/py/check_claim.py > "$body"
judges refused 1 5 "a body broken on purpose"
# Examples that aren't of the node's type, or aren't there, stop the emit with a sentence that names them.
only Examples < "$work/corpus-binding.yaml" > "$work/examples.yaml"
sed 's/"claim-1"/1/' "$work/examples.yaml" > "$work/bad-examples.yaml"
apply "$work/bad-examples.yaml"
verb corpus-check emit '{"binding":"corpus-check-python"}' 400 'the example passed'
delete "$base/namespaces/$ns/Examples/check-claim-examples?$bind_api"
verb corpus-check emit '{"binding":"corpus-check-python"}' 400 'no Examples is there'
apply "$work/examples.yaml"
verb corpus-check emit '{"binding":"corpus-check-python"}' 200 'tests/examples.py'

# Delivery through a request, as the Secretary asks for one: the agent server takes the request, its route names the
# toolkit's deliver_flow, and the package lands on the binding's branch of the stack's repository. It needs the agent
# server set up to deliver: see deploy/README.md. No model is called.
agents="${AGENTS_CONTAINER:-chthonios-agents-agents-1}"
remote="$(docker inspect "$agents" --format '{{range .Config.Env}}{{println .}}{{end}}' 2>/dev/null | sed -n 's/^FLOW_DELIVER_REMOTE=//p' || true)"
# routed TASK: whether the server has the route that answers a task. A praxis brings it: see deploy/README.md.
routed() { [ "$(curl -sS -o /dev/null -w '%{http_code}' "$base/namespaces/context-requests/AgentRoute/$1?apiVersion=agent.chthonios.org/v1")" = 200 ]; }
if [ -z "$remote" ]; then
  echo "skipped: delivery, because the container $agents has no FLOW_DELIVER_REMOTE"
elif ! routed deliver-flow; then
  echo "skipped: delivery, because the praxis delivery isn't installed"
else
  # The repository is in a volume of the stack, so git reads it inside the agent server's container.
  rgit() { docker exec "$agents" git --git-dir "$remote" "$@"; }
  rgit rev-parse --git-dir > /dev/null || fail "the stack's repository isn't at $remote in the container $agents"
  event_api='apiVersion=iac.chthonios.org/v1'
  delivery_since="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  # ask KIND APIVERSION NAME: writes a request for the task deliver-flow with one ref, and prints the request's name.
  # The agent server takes only a request named request-<uuid>.
  ask() {
    local name="request-$(uuidgen | tr 'A-Z' 'a-z')"
    python3 -I -c '
import json, sys, time
name, ns, kind, api, ref = sys.argv[1:]
print(json.dumps({"apiVersion": "iac.chthonios.org/v1", "kind": "Event",
  "metadata": {"namespace": "context-requests", "name": name, "annotations": {
    "context.chthonios.org/protocol": "1", "context.chthonios.org/process": "task", "context.chthonios.org/transition": "requested"}},
  "spec": {"type": "Normal", "reason": "TaskRequested", "time": int(time.time() * 1000), "note": "flow e2e",
    "context": {"task": "deliver-flow", "refs": [{"apiVersion": api, "kind": kind, "namespace": ns, "name": ref}]}}}))' \
      "$name" "$ns" "$1" "$2" "$3" > "$work/$name.json"
    curl -sS --fail-with-body -o "$work/apply.txt" -X POST "$base/resources" -H 'Content-Type: application/json' --data-binary "@$work/$name.json" \
      || fail "the request $name: $(cat "$work/apply.txt")"
    echo "$name"
  }
  # result REQUEST: waits up to 420 seconds, the route's timeout, for the request's result, and saves it.
  result() {
    for _ in $(seq 420); do
      if [ "$(curl -sS -o "$work/$1.result.json" -w '%{http_code}' "$base/namespaces/context-requests/Event/result-$1?$event_api")" = 200 ]; then return; fi
      sleep 1
    done
    fail "the request $1 has no result after 420 seconds"
  }
  # said REQUEST PATH: a value inside the result's spec, or "absent".
  said() {
    python3 -I -c '
import json, sys
value = json.load(open(sys.argv[1]))["spec"]
try:
    for key in sys.argv[2].split("."):
        value = value[key]
    print(json.dumps(value) if isinstance(value, (dict, list, bool)) else value)
except (KeyError, TypeError):
    print("absent")' "$work/$1.result.json" "$2"
  }
  branch="flow/$ns/echo-python"
  head_of() { rgit rev-parse --verify -q "refs/heads/$1" || echo absent; }
  # The test's own branch, which an earlier run may have left. The first delivery below then starts it.
  forget() { rgit update-ref -d "refs/heads/$branch"; }
  forget

  first="$(ask Binding flow-bind.chthonios.org/v1 echo-python)"
  result "$first"
  [ "$(said "$first" reason)" = TaskCompleted ] || fail "the delivery failed: $(cat "$work/$first.result.json")"
  commit="$(said "$first" context.output.commit)"
  [ "$(said "$first" context.output.branch)" = "$branch" ] || fail "the delivery's branch is $(said "$first" context.output.branch)"
  [[ "$commit" =~ ^[0-9a-f]{40}$ ]] && [ "$commit" = "$(head_of "$branch")" ] \
    || fail "the result's commit is $commit, and the branch is at $(head_of "$branch")"
  [ "$(curl -sS "$base/namespaces/$ns/FlowDelivery/echo-python?$flow_api" | python3 -I -c 'import json, sys; print(json.load(sys.stdin)["spec"]["flow"]["commit"])')" = "$commit" ] \
    || fail "the FlowDelivery doesn't hold the commit $commit"
  [ "$(said "$first" context.output.committed)" = true ] || fail "the first delivery made no commit: $(cat "$work/$first.result.json")"
  [ "$(said "$first" context.calls)" = 0 ] || fail "the delivery called a model $(said "$first" context.calls) times"
  [[ "$(said "$first" context.answer)" == *"$branch"* ]] || fail "the delivery's answer is: $(said "$first" context.answer)"
  [ "$(rgit show "$commit:flow-manifest.json" | shasum -a 256 | cut -d' ' -f1)" = "$(emitted echo-python output)" ] \
    || fail "the branch's manifest isn't the emit record's output"
  pass "a request delivers the echo to $branch at ${commit:0:12}, with no model call"

  one="$(ask Binding flow-bind.chthonios.org/v1 echo-python)"
  two="$(ask Binding flow-bind.chthonios.org/v1 echo-python)"
  for r in "$one" "$two"; do
    result "$r"
    [ "$(said "$r" reason)" = TaskCompleted ] && [ "$(said "$r" context.output.committed)" = false ] && [ "$(said "$r" context.output.commit)" = "$commit" ] \
      || fail "a delivery of the same package: $(cat "$work/$r.result.json")"
  done
  [ "$(head_of "$branch")" = "$commit" ] || fail "the branch moved to $(head_of "$branch")"
  pass "two more requests at once make no commit, and name the same one"

  wrong="$(ask Flow flow.chthonios.org/v1 echo-text)"
  result "$wrong"
  [ "$(said "$wrong" reason)" = TaskFailed ] && [ "$(said "$wrong" context.failure)" = 'task input' ] \
    || fail "a request with a Flow for its ref: $(cat "$work/$wrong.result.json")"
  pass "a request whose ref isn't a Binding fails at task input"

  missing="$(ask Binding flow-bind.chthonios.org/v1 echo-missing)"
  result "$missing"
  [ "$(said "$missing" reason)" = TaskFailed ] && [ "$(said "$missing" context.failure)" = prepare ] \
    && [[ "$(said "$missing" context.detail)" == 'delivery failed at emit'* ]] && [ "$(said "$missing" context.calls)" = 0 ] \
    || fail "a request for a binding that isn't stored: $(cat "$work/$missing.result.json")"
  [ "$(head_of "flow/$ns/echo-missing")" = absent ] || fail "a failed delivery made a branch"
  pass "a request for a binding that isn't stored fails at emit, and makes no branch"

  # A body from candidates, all but the model: three parts of a request, finished by hand, and the choice between them.
  # The request itself is never written, so nothing is asked of a model.
  if [ -z "$(docker inspect "$agents" --format '{{range .Config.Env}}{{println .}}{{end}}' | grep '^FLOW_JUDGE_IMAGES=.*python' || true)" ]; then
    echo "skipped: the choice of a body, because the container $agents has no tools for Python"
  elif ! routed choose-body; then
    echo "skipped: the choice of a body, because the praxis bodies isn't installed"
  else
    bodies_branch="flow/$ns/corpus-check-python"
    own="flow-candidates/$ns/corpus-check-python/check-item.check-claim"
    forget_bodies() { for b in "$bodies_branch" "$own/1" "$own/2" "$own/3"; do rgit update-ref -d "refs/heads/$b"; done; }
    forget_bodies
    verb corpus-check emit '{"binding":"corpus-check-python"}' 200 '"verdict":"sound"'
    parted="request-$(uuidgen | tr 'A-Z' 'a-z')"
    # events FILE...: writes each file's Event.
    events() {
      for f in "$@"; do
        curl -sS --fail-with-body -o "$work/apply.txt" -X POST "$base/resources" -H 'Content-Type: application/json' --data-binary "@$f" \
          || fail "the Event in $f: $(cat "$work/apply.txt")"
      done
    }
    python3 -I - "$work" "$ns" "$parted" "$(emitted corpus-check-python output)" <<'PY'
import json, pathlib, sys, time
work, ns, parted, output = sys.argv[1:]
right = pathlib.Path("examples/bodies/py/check_claim.py").read_text()
wrong = right.replace("rest == 1", "rest == 0")
assert wrong != right
def result(name, reason, context):
    (pathlib.Path(work) / f"{name}.json").write_text(json.dumps({"apiVersion": "iac.chthonios.org/v1", "kind": "Event",
        "metadata": {"namespace": "context-requests", "name": f"result-{name}"},
        "spec": {"type": "Normal", "reason": reason, "time": int(time.time() * 1000), "note": "flow e2e", "context": context}}))
def ref(n):
    return {"apiVersion": "flow-bind.chthonios.org/v1", "kind": "Binding", "namespace": ns, "name": "corpus-check-python", "part": f"check-item/check-claim?candidate={n}"}
parts = [f"{parted}-{n}" for n in (1, 2, 3)]
result(parts[0], "TaskCompleted", {"task": "write-body", "refs": [ref(1)], "answer": wrong, "judged": {"output": output}})
result(parts[1], "TaskCompleted", {"task": "write-body", "refs": [ref(2)], "answer": "```python\n" + right + "```", "judged": {"output": output}})
result(parts[2], "TaskFailed", {"task": "write-body", "refs": [ref(3)], "failure": "model or citation"})
result(parted, "TaskCompleted", {"task": "write-bodies", "items": parts, "output": {"node": "check-item/check-claim"}})
PY
    events "$work/$parted-1.json" "$work/$parted-2.json" "$work/$parted-3.json" "$work/$parted.json"
    choose() {
      local name="request-$(uuidgen | tr 'A-Z' 'a-z')"
      python3 -I -c '
import json, sys, time
name, ns, parted = sys.argv[1:]
print(json.dumps({"apiVersion": "iac.chthonios.org/v1", "kind": "Event",
  "metadata": {"namespace": "context-requests", "name": name, "annotations": {
    "context.chthonios.org/protocol": "1", "context.chthonios.org/process": "task", "context.chthonios.org/transition": "requested"}},
  "spec": {"type": "Normal", "reason": "TaskRequested", "time": int(time.time() * 1000), "note": "flow e2e",
    "context": {"task": "choose-body", "refs": [{"apiVersion": "iac.chthonios.org/v1", "kind": "Event", "namespace": "context-requests", "name": parted},
      {"apiVersion": "flow-bind.chthonios.org/v1", "kind": "Binding", "namespace": ns, "name": "corpus-check-python", "part": "check-claim?count=3"}]}}}))' \
        "$name" "$ns" "$parted" > "$work/$name.json"
      events "$work/$name.json"
      echo "$name"
    }
    chosen="$(choose)"
    result "$chosen"
    [ "$(said "$chosen" reason)" = TaskCompleted ] && [ "$(said "$chosen" context.output.chosen)" = 2 ] && [ "$(said "$chosen" context.calls)" = 0 ] \
      || fail "the choice of a body: $(cat "$work/$chosen.result.json")"
    python3 -I - "$work/$chosen.result.json" <<'PY' || fail "the candidates: $(said "$chosen" context.output.candidates)"
import json, sys
found = json.load(open(sys.argv[1]))["spec"]["context"]["output"]["candidates"]
sys.exit([(c["n"], c["verdict"], c.get("passed"), c.get("of")) for c in found] != [(1, "refused", 5, 8), (2, "accepted", 8, 8), (3, "error", None, None)])
PY
    [ "$(head_of "$own/1")" != absent ] && [ "$(head_of "$own/2")" != absent ] && [ "$(head_of "$own/3")" = absent ] || fail "the candidates' branches aren't those of the two that gave a file"
    at=src/corpus_check/bodies/check_item/check_claim.py
    [ "$(rgit show "$bodies_branch:$at")" = "$(cat examples/bodies/py/check_claim.py)" ] || fail "the binding's branch doesn't hold the right body"
    if grep -q "removeprefix\|long-number" "$work/$chosen.result.json"; then fail "the result holds a body or a hidden example"; fi
    held="$(head_of "$bodies_branch")"
    repeated="$(choose)"
    result "$repeated"
    [ "$(said "$repeated" context.output.commit)" = "$held" ] && [ "$(head_of "$bodies_branch")" = "$held" ] || fail "the same choice again moved the branch"
    pass "of three candidates the right one is on $bodies_branch, with no model call, and the same request again makes no commit"
    forget_bodies
  fi

  # grep reads files, not a pipe: with pipefail, a writer cut off at the first match would read as no match.
  if grep -qF -e "$remote" "$work"/request-*.result.json; then fail "a result holds the repository's path"; fi
  docker logs --since "$delivery_since" "$agents" > "$work/agents.log" 2>&1 || fail "the agent server's log can't be read"
  if grep -qF -e "$remote" "$work/agents.log"; then fail "the agent server's log holds the repository's path"; fi
  pass "no result and no log line names the repository"
  forget
fi
image="${FLOW_IMAGE:-chthonios/context-flow-server:local}"
docker run --rm -v "$work/echo:/p:ro" -w /p --entrypoint python "$image" \
  -B -m unittest discover -s tests > "$work/tests.txt" 2>&1 || fail "the emitted package's tests: $(tail -5 "$work/tests.txt")"
pass "the emitted package's tests: $(tail -1 "$work/tests.txt")"
docker run --rm -v "$work/echo:/p:ro" -w /p -e PYTHONPATH=src --entrypoint python "$image" -B -c \
  'import fading_echo as e; print(e.echo(e.SplitTextInput(text="one two three", delimiter=" ", separator=None)).value.lines)' \
  > "$work/echo.txt" 2>&1 && [ "$(cat "$work/echo.txt")" = 3 ] || fail "the exported echo: $(cat "$work/echo.txt")"
pass "the name the binding exports runs the echo"

# An interface. The echo's binding has a command, fading-echo, over echo-text. The emit holds its module, and the
# command takes its text after the switches or on standard input. A run that rests at the quiet handoff prints nothing.
verb echo-text emit '{"binding":"echo-python"}' 200 'src/fading_echo/cli.py'
grep -qF 'fading-echo = "fading_echo.cli:fading_echo"' "$work/echo/pyproject.toml" || fail "the package has no script for its command"
speak() { docker run --rm -i -v "$work/echo:/p:ro" -w /p -e PYTHONPATH=src --entrypoint python "$image" -B -c \
  'import sys; from fading_echo.cli import fading_echo; sys.exit(fading_echo())' "$@"; }
[ "$(echo 'one two three' | speak)" = "$(printf 'one two three\none two\none')" ] || fail "the command, from standard input: $(echo 'one two three' | speak 2>&1)"
[ "$(speak --delimiter=, --separator=' | ' one,two,three < /dev/null)" = 'one,two,three | one,two | one' ] \
  || fail "the command, with switches: $(speak --delimiter=, --separator=' | ' one,two,three < /dev/null 2>&1)"
said="$(printf '' | speak)" && [ -z "$said" ] || fail "an empty echo should print nothing and exit 0: $said"
pass "the command echoes its text, and says nothing for nothing"
# A command needs a profile that says how one is built.
apply "$work/command-no-direction.yaml"
asks command-no-direction '{}' '"emits":false'
grep -qF 'no command direction' "$work/asked.json" || fail "the check doesn't name the command direction: $(cat "$work/asked.json")"
verb echo-text emit '{"binding":"command-no-direction"}' 400 'no command direction'
# A command fronts one flow: the server refuses one of two operations when it is written.
code="$(curl -sS -o "$work/apply.txt" -w '%{http_code}' -X POST "$base/resources" -H 'Content-Type: application/yaml' --data-binary "@$work/command-of-two.yaml")"
[ "$code" != 200 ] && [ "$(curl -sS -o /dev/null -w '%{http_code}' "$base/namespaces/$ns/Binding/command-of-two?$bind_api")" = 404 ] \
  || fail "the server kept a command of two operations: HTTP $code"
pass "a command of two operations is refused when it is written"
# Only a handoff can be quiet. The schema can't know which node is one, so the program says.
apply "$work/quiet-an-ending.yaml"
asks quiet-an-ending '{}' '"emits":false'
grep -qF 'echo-words/join, which is a function node and no handoff' "$work/asked.json" || fail "the check doesn't say why: $(cat "$work/asked.json")"

# An API. The echo's binding has one, Fading echo, over echo-text. The emit holds the application and the description
# Lean wrote. Text sent is text back, JSON sent is JSON back, and a run that rests at the quiet handoff is a 204.
verb echo-text emit '{"binding":"echo-python"}' 200 'src/fading_echo/api.py'
grep -qF 'src/fading_echo/openapi.json' "$work/reply.txt" || fail "the emit holds no description"
grep -qF '"/echo-text"' "$work/echo/src/fading_echo/openapi.json" || fail "the description has no path for the echo"
docker run --rm -v "$work/echo:/p:ro" -w /p -e PYTHONPATH=src --entrypoint python "$image" -B -W ignore -c '
import json
from fastapi.testclient import TestClient
from fading_echo.api import app
c = TestClient(app)
text = c.post("/echo-text", content=b"one two three", headers={"content-type": "text/plain"})
assert (text.status_code, text.headers["content-type"].split(";")[0], text.text) == (200, "text/plain", "one two three\none two\none"), text.text
comma = c.post("/echo-text?delimiter=,", content=b"one,two", headers={"content-type": "text/plain"})
assert comma.text == "one,two\none", comma.text
body = json.dumps({"text": "one two", "delimiter": " ", "separator": None})
said = c.post("/echo-text", content=body, headers={"content-type": "application/json"})
assert (said.status_code, said.json()) == (200, {"ended": "echo", "case": "Spoken", "value": {"text": "one two\none", "lines": 2}}), said.text
quiet = c.post("/echo-text", content=b"", headers={"content-type": "text/plain"})
assert (quiet.status_code, quiet.content) == (204, b""), quiet.text
assert c.post("/echo-text", content=b"{", headers={"content-type": "application/json"}).status_code == 422
assert c.get("/openapi.json").json()["info"]["title"] == "Fading echo"
' > "$work/api.txt" 2>&1 || fail "the emitted API: $(tail -5 "$work/api.txt")"
pass "the API echoes text as text and JSON as JSON, and replies 204 to nothing"
# An API needs a profile that says how one is built.
apply "$work/api-no-direction.yaml"
asks api-no-direction '{}' '"emits":false'
grep -qF 'no api direction' "$work/asked.json" || fail "the check doesn't name the api direction: $(cat "$work/asked.json")"
verb echo-text emit '{"binding":"api-no-direction"}' 400 'no api direction'
# An API fronts a flow once. The schema can't compare two references, so the program says.
apply "$work/api-flow-twice.yaml"
asks api-flow-twice '{}' '"emits":false'
grep -qF 'the flow echo-text is there twice' "$work/asked.json" || fail "the check doesn't say why: $(cat "$work/asked.json")"

# A binding that changes. zones has one node, which asks what instant a local time is. Its binding follows a profile,
# and another profile says the later instant where a local time comes twice. Nothing is checked or emitted when the
# binding is written: the binding's check says the record is no longer current, and the next emit follows.
apply "$work/zones.yaml"
becomes zones-check sound
before="$(checks)"
$chth flow emit zones --base "$base" --namespace "$ns" --binding zones-python --out "$work/zones-1" > "$work/emit.json" \
  || fail "chth-ctx flow emit zones: $(cat "$work/emit.json")"
asks zones-python '{}' '"current":true'
first_digest="$(asked bindingDigest)"; first_output="$(asked output)"
deploy/change-profile.sh zones-python python-later "$ns" "$base" > /dev/null
asks zones-python '{}' '"current":false'
[ "$(asked bindingDigest)" != "$first_digest" ] && [ "$(asked output)" != "$first_output" ] || fail "the changed binding has the digests it had"
[ "$(emitted zones-python output)" = "$first_output" ] || fail "the record changed before an emit"
pass "a changed binding has another digest, and its record is no longer current"
$chth flow emit zones --base "$base" --namespace "$ns" --binding zones-python --out "$work/zones-2" > "$work/emit.json" \
  || fail "chth-ctx flow emit zones, again: $(cat "$work/emit.json")"
asks zones-python '{}' '"current":true'
[ "$(emitted zones-python output)" = "$(asked output)" ] || fail "the record didn't follow the emit"
[ "$(diff -rq "$work/zones-1" "$work/zones-2" | sed -E 's|^Files .*/zones-1/([^ ]+) and .*|\1|' | sort | tr '\n' ' ')" \
  = "flow-directions.json flow-manifest.json src/zones/provided.py tests/test_provided.py " ] \
  || fail "the two packages differ in: $(diff -rq "$work/zones-1" "$work/zones-2")"
grep -q 'fold=1' "$work/zones-2/src/zones/provided.py" && ! grep -q 'fold=1' "$work/zones-1/src/zones/provided.py" \
  || fail "the later instant isn't what changed"
pass "the output follows the binding: one function, its test, the directions and the manifest"
for d in zones-1 zones-2; do
  docker run --rm -v "$work/$d:/p:ro" -w /p --entrypoint python "$image" -B -m unittest discover -s tests > "$work/tests.txt" 2>&1 \
    || fail "the tests of $d: $(tail -5 "$work/tests.txt")"
done
pass "both packages pass their own tests"
sleep 5
[ "$(checks)" = "$before" ] || fail "changing a binding started $(( $(checks) - before )) checks"
pass "changing a binding starts no check"
# A record goes with its binding, at the next check of the namespace.
delete "$base/namespaces/$ns/Binding/zones-python?$bind_api"
verb zones check '{}' 200 '"status":"sound"'
[ "$(emitted zones-python output)" != absent ] || fail "the check verb of one flow deleted a record"
proof no-such-obligation 'trivial'
for _ in $(seq 360); do [ "$(emitted zones-python output)" = absent ] && break; sleep 0.5; done
[ "$(emitted zones-python output)" = absent ] || fail "the record of a deleted binding is still there after a check of the namespace"
pass "the record of a deleted binding goes at the next check of the namespace"
delete "$base/namespaces/$ns/Proof/no-such-obligation?$flow_api"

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
