#!/bin/sh
# Emits each golden package under examples/emitted again, with the program in the build container.
#   tools/emit_golden.sh
set -e
cd "$(dirname "$0")/.."
./dev.sh sh -c '
  lake build flow >/dev/null &&
  lake env .lake/build/bin/flow emit examples/fading-echo.json echo-text --proofs examples/fading-echo.proofs.json --out examples/emitted/fading-echo &&
  lake env .lake/build/bin/flow emit examples/emitted/shapes.json json --allow-open --out examples/emitted/shapes &&
  lake env .lake/build/bin/flow emit examples/corpus-check.json corpus-check --out examples/emitted/corpus-check &&
  lake env .lake/build/bin/flow emit examples/emitted/ops.json ops --out examples/emitted/ops &&
  lake env .lake/build/bin/flow emit examples/order.json order-total --proofs examples/order.proofs.json --out examples/emitted/order &&
  lake env .lake/build/bin/flow emit examples/label.json label-file --proofs examples/label.proofs.json --out examples/emitted/label &&
  lake env .lake/build/bin/flow emit examples/zones.json zones --binding examples/bindings/zones.json --out examples/emitted/zones &&
  lake env .lake/build/bin/flow emit examples/zones.json zones --binding examples/bindings/zones-later.json --out examples/emitted/zones-later'
