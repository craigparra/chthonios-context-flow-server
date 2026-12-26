#!/bin/sh
# Emits each golden Rust package under examples/emitted/rs again, with the program in the build container. Each has
# its binding in examples/bindings/rs. A body file that is there is kept.
#   tools/emit_golden_rs.sh
set -e
cd "$(dirname "$0")/.."
./dev.sh sh -c '
  lake build flow >/dev/null &&
  lake env .lake/build/bin/flow emit examples/fading-echo.json echo-text --proofs examples/fading-echo.proofs.json --binding examples/bindings/rs/fading-echo.json --out examples/emitted/rs/fading-echo &&
  lake env .lake/build/bin/flow emit examples/emitted/shapes.json json --allow-open --binding examples/bindings/rs/shapes.json --out examples/emitted/rs/shapes &&
  lake env .lake/build/bin/flow emit examples/corpus-check.json corpus-check --binding examples/bindings/rs/corpus-check.json --out examples/emitted/rs/corpus-check &&
  lake env .lake/build/bin/flow emit examples/emitted/ops.json ops --binding examples/bindings/rs/ops.json --out examples/emitted/rs/ops &&
  lake env .lake/build/bin/flow emit examples/order.json order-total --proofs examples/order.proofs.json --binding examples/bindings/rs/order.json --out examples/emitted/rs/order &&
  lake env .lake/build/bin/flow emit examples/loan-approval.json loan-approval --proofs examples/loan-approval.proofs.json --binding examples/bindings/rs/loan-approval.json --out examples/emitted/rs/loan-approval &&
  lake env .lake/build/bin/flow emit examples/label.json label-file --proofs examples/label.proofs.json --binding examples/bindings/rs/label.json --out examples/emitted/rs/label &&
  lake env .lake/build/bin/flow emit examples/zones.json zones --binding examples/bindings/rs/zones.json --out examples/emitted/rs/zones &&
  lake env .lake/build/bin/flow emit examples/zones.json zones --binding examples/bindings/rs/zones-later.json --out examples/emitted/rs/zones-later'
