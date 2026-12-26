#!/bin/sh
# Emits each golden Rust package under examples/emitted/rs again, with the program in the build container. Each has
# its binding in examples/bindings/rs.
#   tools/emit_golden_rs.sh
set -e
cd "$(dirname "$0")/.."
./dev.sh sh -c '
  lake build flow >/dev/null &&
  lake env .lake/build/bin/flow emit examples/fading-echo.json echo-text --proofs examples/fading-echo.proofs.json --binding examples/bindings/rs/fading-echo.json --out examples/emitted/rs/fading-echo &&
  lake env .lake/build/bin/flow emit examples/emitted/shapes.json json --allow-open --binding examples/bindings/rs/shapes.json --out examples/emitted/rs/shapes &&
  lake env .lake/build/bin/flow emit examples/emitted/ops.json ops --binding examples/bindings/rs/ops.json --out examples/emitted/rs/ops'
