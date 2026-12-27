#!/usr/bin/env bash
# Holds the languages together: the corpus check in each, judged by `chth-ctx flow judge` in the language's image. The
# stub is refused with every example failed, and the body in examples/bodies/<language> is accepted with all of them
# passed. It needs Docker and chthonios-context-agents beside this repository, or CHTH_CTX.
#   tools/test_judged.sh [py|js|java|rs ...]
set -euo pipefail
cd "$(dirname "$0")/.."
chth="${CHTH_CTX:-node ../chthonios-context-agents/bin/cli.js}"
work="$(mktemp -d "${TMPDIR:-/tmp}/flow-judged.XXXXXX")"
trap 'rm -rf "$work"' EXIT
[ $# -gt 0 ] || set -- py js java rs

judged() { # LANGUAGE WHAT VERDICT PASSED
  $chth flow judge "$work/$1" > "$work/$1.json" 2> "$work/$1.txt" || true
  python3 -I - "$work/$1.json" "$3" "$4" "$1, $2" <<'PY' || { tail -20 "$work/$1.txt" >&2; exit 1; }
import json, sys
found = json.load(open(sys.argv[1]))
verdict, passed, what = sys.argv[2], int(sys.argv[3]), sys.argv[4]
got = (found["verdict"], found["gate"], (found["examples"] or {}).get("passed"), (found["examples"] or {}).get("of"))
if got != (verdict, "passed", passed, 8) or (verdict == "accepted" and not found["mutation"]["breaks"]):
    sys.exit(f"FAIL: {what}: {json.dumps(found)}")
broken = found["mutation"]
print(f"ok: {what}: {verdict}, {passed} of 8" + (f", {broken['survived']} of {broken['breaks']} breaks survive" if broken else ""))
PY
}

for language in "$@"; do
  package="examples/emitted/$language/corpus-check"
  [ "$language" = py ] && package=examples/emitted/corpus-check
  cp -R "$package" "$work/$language"
  written="$(find "examples/bodies/$language" -type f)"
  # The body's place is the manifest's to say: the generator names the file.
  target="$(python3 -I -c 'import json, sys; print(next(b["path"] for b in json.load(open(sys.argv[1]))["bodies"] if b["node"] == "check-claim"))' "$package/flow-manifest.json")"
  judged "$language" "a stub" refused 0
  cp "$written" "$work/$language/$target"
  judged "$language" "$written" accepted 8
done
