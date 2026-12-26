#!/bin/sh
# Emits each golden JavaScript package under examples/emitted/js again, with the program in the build container:
# one for each binding in examples/bindings/js.
#   tools/emit_golden_js.sh
set -e
cd "$(dirname "$0")/.."
# The flow file of each binding, the flow it binds, and what else `flow emit` is told.
source_of() {
  case "$1" in
    fading-echo|fading-echo-express|fading-echo-hono) echo "examples/fading-echo.json echo-text --proofs examples/fading-echo.proofs.json" ;;
    shapes) echo "examples/emitted/shapes.json json --allow-open" ;;
    corpus-check) echo "examples/corpus-check.json corpus-check" ;;
    ops) echo "examples/emitted/ops.json ops" ;;
    order) echo "examples/order.json order-total --proofs examples/order.proofs.json" ;;
    loan-approval) echo "examples/loan-approval.json loan-approval --proofs examples/loan-approval.proofs.json" ;;
    label) echo "examples/label.json label-file --proofs examples/label.proofs.json" ;;
    zones|zones-later) echo "examples/zones.json zones" ;;
    *) echo "tools/emit_golden_js.sh: no flow file is known for the binding $1" >&2; return 1 ;;
  esac
}
# The program holds the texts under Emit/Js/runtime from when Emit.Js.Runtime was built, and Lake doesn't see a change
# to one, so that module is built again here.
commands="rm -f .lake/build/lib/lean/Emit/Js/Runtime.* .lake/build/ir/Emit/Js/Runtime.* && lake build flow >/dev/null"
for binding in examples/bindings/js/*.json; do
  name="$(basename "$binding" .json)"
  commands="$commands && lake env .lake/build/bin/flow emit $(source_of "$name") --binding $binding --out examples/emitted/js/$name"
done
./dev.sh sh -c "$commands"
