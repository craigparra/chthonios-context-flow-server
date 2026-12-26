#!/bin/sh
# Runs the generated tests of each golden JavaScript package under examples/emitted/js, with Node in a container.
# A package that names no dependency needs only Node, and nothing is installed for it. One that names any, as a
# package with an API does, is copied inside the container, and what it names is installed into the copy: no
# node_modules and no lock file ever reaches a checked-in package. npm's cache is the Docker volume flow-npm-js.
#   tools/test_emitted_js.sh [package ...]
set -e
cd "$(dirname "$0")/.."
. tools/lang-images.env
if [ "$#" -gt 0 ]; then
  packages=""
  for name in "$@"; do packages="$packages examples/emitted/js/$name/"; done
else
  packages="$(echo examples/emitted/js/*/)"
fi
for package in $packages; do
  echo "$package"
  if grep -q 'ependencies"' "$package/package.json"; then
    docker run --rm -v "$PWD/$package":/package:ro -v flow-npm-js:/npm-cache -e npm_config_cache=/npm-cache \
      -e npm_config_update_notifier=false "$JS_IMAGE" sh -c \
      'cp -R /package /tmp/package && cd /tmp/package && npm install --no-audit --no-fund --no-package-lock --loglevel=error >/dev/null && node --test'
  else
    docker run --rm -v "$PWD/$package":/package:ro -w /package "$JS_IMAGE" node --test
  fi
done
