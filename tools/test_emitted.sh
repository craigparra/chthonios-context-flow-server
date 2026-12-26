#!/bin/sh
# Runs the generated tests of each golden Python package under examples/emitted, with the service's Python.
# Another language's packages are under examples/emitted/<language>, and tools/test_emitted_<language>.sh runs theirs.
#   tools/test_emitted.sh
set -e
cd "$(dirname "$0")/.."
python="${PYTHON:-service/.venv/bin/python}"
case "$python" in /*) ;; *) python="$PWD/$python" ;; esac
for package in examples/emitted/*/; do
  # A folder of another language's packages, which that language's own script tests.
  case "$(basename "$package")" in js|java|rs) continue ;; esac
  echo "$package"
  (cd "$package" && "$python" -I -B -m unittest discover -s tests)
done
