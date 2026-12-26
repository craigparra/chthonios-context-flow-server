#!/bin/sh
# Emits each golden Java package under examples/emitted/java again, with the program in the build container. Each is
# emitted with its binding in examples/bindings/java.
#   tools/emit_golden_java.sh
set -e
cd "$(dirname "$0")/.."
# The generator holds its Java sources, Emit/Java/runtime and Emit/Java/tests, as text, and lake doesn't see a change to
# one. So the module that holds them is built again each time.
./dev.sh sh -c '
  rm -f .lake/build/lib/lean/Emit/Java/Package.olean &&
  lake build flow >/dev/null &&
  lake env .lake/build/bin/flow emit examples/fading-echo.json echo-text --proofs examples/fading-echo.proofs.json --binding examples/bindings/java/fading-echo.json --out examples/emitted/java/fading-echo'
