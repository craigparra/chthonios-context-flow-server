#!/bin/sh
# Emits each golden Java package under examples/emitted/java again, with the program in the build container. Each is
# emitted with its binding in examples/bindings/java.
#   tools/emit_golden_java.sh
set -e
cd "$(dirname "$0")/.."
# The generator holds its Java sources, Emit/Java/runtime and Emit/Java/tests, as text, and lake doesn't see a change to
# one. So the module that holds them is built again each time.
./dev.sh sh -c '
  rm -f .lake/build/lib/lean/Emit/Java/Package.olean .lake/build/lib/lean/Emit/Java/Cli.olean .lake/build/lib/lean/Emit/Java/Api.olean .lake/build/lib/lean/Emit/Java/Judge.olean &&
  lake build flow >/dev/null &&
  lake env .lake/build/bin/flow emit examples/fading-echo.json echo-text --proofs examples/fading-echo.proofs.json --binding examples/bindings/java/fading-echo.json --out examples/emitted/java/fading-echo &&
  lake env .lake/build/bin/flow emit examples/emitted/shapes.json json --allow-open --binding examples/bindings/java/shapes.json --out examples/emitted/java/shapes &&
  lake env .lake/build/bin/flow emit examples/corpus-check.json corpus-check --binding examples/bindings/java/corpus-check.json --out examples/emitted/java/corpus-check &&
  lake env .lake/build/bin/flow emit examples/emitted/ops.json ops --binding examples/bindings/java/ops.json --out examples/emitted/java/ops &&
  lake env .lake/build/bin/flow emit examples/order.json order-total --proofs examples/order.proofs.json --binding examples/bindings/java/order.json --out examples/emitted/java/order &&
  lake env .lake/build/bin/flow emit examples/loan-approval.json loan-approval --proofs examples/loan-approval.proofs.json --binding examples/bindings/java/loan-approval.json --out examples/emitted/java/loan-approval &&
  lake env .lake/build/bin/flow emit examples/label.json label-file --proofs examples/label.proofs.json --binding examples/bindings/java/label.json --out examples/emitted/java/label &&
  lake env .lake/build/bin/flow emit examples/zones.json zones --binding examples/bindings/java/zones.json --out examples/emitted/java/zones &&
  lake env .lake/build/bin/flow emit examples/zones.json zones --binding examples/bindings/java/zones-later.json --out examples/emitted/java/zones-later'
