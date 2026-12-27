#!/usr/bin/env bash
# Holds the languages together: the corpus check in each, judged by `chth-ctx flow judge` in the language's image. The
# stub is refused with every example failed, and the body in examples/bodies/<language> is accepted with all of them
# passed. So are bodies that are nearly right: one unfinished for an input that is no example, one that ends the
# process on it, and one that prints a line it doesn't end. An example its node's ensures refuses is an error. With
# two judged nodes and one body written, the package is refused, and that one node alone is accepted. That package is
# emitted here, with the program in the build container: build it first, with ./dev.sh lake build flow. It needs Docker and chthonios-context-agents beside this repository, or CHTH_CTX.
#   tools/test_judged.sh [py|js|java|rs ...]
set -euo pipefail
cd "$(dirname "$0")/.."
chth="${CHTH_CTX:-node ../chthonios-context-agents/bin/cli.js}"
work="$(mktemp -d "${TMPDIR:-/tmp}/flow-judged.XXXXXX")"
mkdir -p out
two="$(mktemp -d out/judged.XXXXXX)"
trap 'rm -rf "$work" "$two"' EXIT
[ $# -gt 0 ] || set -- py js java rs

judged() { # FOLDER WHAT VERDICT GATE PASSED CONTRACT [OF [NODE]], where VERDICT may be two and a dash is any
  $chth flow judge "$work/$1" ${8:+--node "$8"} > "$work/$1.json" 2> "$work/$1.txt" || true
  python3 -I - "$work/$1.json" "$@" <<'PY' || { tail -20 "$work/$1.txt" >&2; exit 1; }
import json, sys
found = json.load(open(sys.argv[1]))
language, what, verdict, gate, passed, contract = sys.argv[2:8]
of = int((sys.argv[8:] or [8])[0])
examples = found["examples"] or {}
got = [found["gate"], str(examples.get("passed", "-")), ",".join(examples.get("contract", [])) or "-"]
wrong = found["verdict"] not in verdict.split("|") or any(w not in ("-", g) for w, g in zip((gate, passed, contract), got))
if examples and examples["of"] != of:
    wrong = True
if wrong or (found["verdict"] == "accepted" and not found["mutation"]["breaks"]):
    sys.exit(f"FAIL: {language}, {what}: {json.dumps(found)}")
broken = found["mutation"]
print(f"ok: {language}, {what}: {found['verdict']}" + (f", {got[1]} of {of}" if examples else "") + (f", {broken['survived']} of {broken['breaks']} breaks survive" if broken else ""))
PY
}

# Writes the right body with a line of its own at the start of it, or changes a generated file and its digest.
change() { # LANGUAGE TARGET WHICH
  python3 -I - "$work/$1" "$1" "$2" "$3" <<'PY'
import hashlib, json, pathlib, sys
root, language, target, which = pathlib.Path(sys.argv[1]), *sys.argv[2:]
opening = {"py": "def check_claim(input: ClaimValue):\n", "js": "export function checkClaim(input) {\n",
           "java": "checkClaim(ClaimValue input) {\n", "rs": "Option<types::CheckClaimOutput>, Fault> {\n"}[language]
line = {
    "unfinished": {"py": '    if input.id == "claim-3":\n        raise NotImplementedError("later")\n',
                   "js": '  if (input.id === "claim-3") throw new NoBody("check-claim", "check-item");\n',
                   "java": '        if (input.id().equals("claim-3")) { throw new UnsupportedOperationException("check-claim of check-item has no body yet"); }\n',
                   "rs": '    if input.id == "claim-3" { return Err(Fault::NoBody { flow: "check-item", node: "check-claim" }); }\n'},
    "ends": {"py": '    if input.id == "claim-3":\n        __import__("os")._exit(0)\n', "js": '  if (input.id === "claim-3") process.exit(0);\n',
             "java": '        if (input.id().equals("claim-3")) { System.exit(0); }\n', "rs": '    if input.id == "claim-3" { std::process::exit(0); }\n'},
    "prints": {"py": '    print("seen", end="", flush=True)\n', "js": '  process.stdout.write("seen");\n',
               "java": '        System.out.print("seen");\n', "rs": '    print!("seen");\n'},
}
if which == "ensures":
    path = {"py": "src/corpus_check/check_item.py", "js": "src/check-item.js", "java": "src/main/java/flows/corpuscheck/CheckItem.java",
            "rs": "src/flows/check_item.rs"}[language]
    whole = {
        "py": ("def _ensures_check_claim(input: ClaimValue, output: CheckClaimOutput) -> bool:", "return True", "return False"),
        "js": ('key: "checkClaim",', "ensures: () => true", "ensures: () => false"),
        "java": ("static boolean ensuresCheckClaim(ClaimValue input, CheckClaimOutput output) {", "return true", "return false"),
        "rs": ("pub fn ensures_check_claim(", "Ok(true)", "Ok(false)"),
    }[language]
    text = (root / path).read_text()
    at = text.index(whole[1], text.index(whole[0]))
    text = text[:at] + whole[2] + text[at + len(whole[1]):]
    (root / path).write_text(text)
    manifest = json.loads((root / "flow-manifest.json").read_text())
    next(f for f in manifest["files"] if f["path"] == path)["sha256"] = hashlib.sha256(text.encode()).hexdigest()
    # The generated tests hold the ensures too, and would fail first.
    manifest["tests"]["tests"] = ["true"]
    (root / "flow-manifest.json").write_text(json.dumps(manifest))
else:
    text = (root / target).read_text()
    if text.count(opening) != 1:
        sys.exit(f"the body in {target} doesn't open as this script expects")
    text = text.replace(opening, opening + line[which][language])
    if (language, which) == ("js", "unfinished"):
        text = 'import { NoBody } from "../../runtime.js";\n' + text
    (root / target).write_text(text)
PY
}

for language in "$@"; do
  package="examples/emitted/$language/corpus-check"
  [ "$language" = py ] && package=examples/emitted/corpus-check
  cp -R "$package" "$work/$language"
  written="$(find "examples/bodies/$language" -type f)"
  # The body's place is the manifest's to say: the generator names the file.
  target="$(python3 -I -c 'import json, sys; print(next(b["path"] for b in json.load(open(sys.argv[1]))["bodies"] if b["node"] == "check-claim"))' "$package/flow-manifest.json")"
  judged "$language" "a stub" refused passed 0 -
  cp "$written" "$work/$language/$target"
  judged "$language" "$written" accepted passed 8 -
  again() { cp "$written" "$work/$language/$target"; change "$language" "$target" "$1"; }
  again unfinished
  judged "$language" "a body unfinished for an input that is no example" refused passed 8 check-item/check-claim/example-2
  again ends
  judged "$language" "a body that ends the process" "error|refused" - - -
  again prints
  judged "$language" "a body that prints a line it doesn't end" accepted passed 8 -
  cp "$written" "$work/$language/$target"
  change "$language" "$target" ensures
  judged "$language" "examples the node's ensures refuses" error passed - -
  grep -q "breaks what check-claim ensures" "$work/$language.json" || { echo "FAIL: $language: the reason names no example" >&2; exit 1; }

  # The same package with an example for a second node, whose body stays a stub.
  bindings=examples/bindings/$language
  [ "$language" = py ] && bindings=examples/bindings
  python3 -I - "$bindings/corpus-check.json" "$two/$language.json" <<'PY'
import json, sys
binding = json.load(open(sys.argv[1]))
binding["judgedBy"]["check-item/check-unit"] = {"name": "check-unit-examples", "flow": "check-item", "node": "check-unit",
    "cases": [{"name": "nothing", "in": {"id": ""}, "out": None}]}
json.dump(binding, open(sys.argv[2], "w"))
PY
  ./dev.sh lake env .lake/build/bin/flow emit examples/corpus-check.json corpus-check --binding "$two/$language.json" --out "$two/$language" > /dev/null
  rm -rf "${work:?}/$language"
  cp -R "$two/$language" "$work/$language"
  cp "$written" "$work/$language/$target"
  judged "$language" "one body of two written" refused passed 8 - 9
  judged "$language" "the written one of the two, alone" accepted passed 8 - 8 check-item/check-claim
done
