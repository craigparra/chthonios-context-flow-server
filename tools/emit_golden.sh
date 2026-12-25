#!/bin/sh
# Emits each golden package under examples/emitted again, with the program in the build container.
#   tools/emit_golden.sh
set -e
cd "$(dirname "$0")/.."
./dev.sh sh -c '
  lake build flow >/dev/null &&
  lake env .lake/build/bin/flow emit examples/fading-echo.json echo-text --proofs examples/fading-echo.proofs.json --binding examples/bindings/fading-echo.json --out examples/emitted/fading-echo &&
  lake env .lake/build/bin/flow emit examples/emitted/shapes.json json --allow-open --binding examples/bindings/shapes.json --out examples/emitted/shapes &&
  lake env .lake/build/bin/flow emit examples/corpus-check.json corpus-check --binding examples/bindings/corpus-check.json --out examples/emitted/corpus-check &&
  lake env .lake/build/bin/flow emit examples/emitted/ops.json ops --binding examples/bindings/ops.json --out examples/emitted/ops &&
  lake env .lake/build/bin/flow emit examples/order.json order-total --proofs examples/order.proofs.json --binding examples/bindings/order.json --out examples/emitted/order &&
  lake env .lake/build/bin/flow emit examples/loan-approval.json loan-approval --proofs examples/loan-approval.proofs.json --binding examples/bindings/loan-approval.json --out examples/emitted/loan-approval &&
  lake env .lake/build/bin/flow emit examples/label.json label-file --proofs examples/label.proofs.json --binding examples/bindings/label.json --out examples/emitted/label &&
  lake env .lake/build/bin/flow emit examples/zones.json zones --binding examples/bindings/zones.json --out examples/emitted/zones &&
  lake env .lake/build/bin/flow emit examples/zones.json zones --binding examples/bindings/zones-later.json --out examples/emitted/zones-later'
