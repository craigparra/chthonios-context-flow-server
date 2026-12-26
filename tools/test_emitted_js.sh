#!/bin/sh
# Runs the generated tests of each golden JavaScript package under examples/emitted/js, with Node in a container.
# Nothing is installed: a package needs only Node.
#   tools/test_emitted_js.sh
set -e
cd "$(dirname "$0")/.."
. tools/lang-images.env
for package in examples/emitted/js/*/; do
  echo "$package"
  docker run --rm -v "$PWD/$package":/package:ro -w /package "$JS_IMAGE" node --test
done
