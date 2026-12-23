#!/bin/sh
# Runs the generated tests of each golden package under examples/emitted, with the service's Python.
#   tools/test_emitted.sh
set -e
cd "$(dirname "$0")/.."
python="${PYTHON:-service/.venv/bin/python}"
for package in examples/emitted/*/; do
  echo "$package"
  (cd "$package" && "$OLDPWD/$python" -I -B -m unittest discover -s tests)
done
