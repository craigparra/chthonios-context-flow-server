#!/bin/sh
# Runs the generated tests of each golden JavaScript package under examples/emitted/js, with Node in a container.
# A package that names no dependency needs only Node, and nothing is installed for it. One that names any, as a
# package with an API does, is copied inside the container, and what it names is installed into the copy: no
# node_modules and no lock file ever reaches a checked-in package. npm's cache is the Docker volume flow-npm-js.
# With no package named, two packages are then mounted in one application, each under a path of its own:
# tools/test_mounted_js.mjs.
# And the corpus check is judged as `chth-ctx flow judge` would: its examples and the breaks of its body, on the stub and
# on the body of examples/bodies/js: tools/test_judged_js.mjs.
#   tools/test_emitted_js.sh [package ...]
set -e
cd "$(dirname "$0")/.."
. tools/lang-images.env
if [ "$#" -gt 0 ]; then
  packages=""
  for name in "$@"; do
    # A name that is no package is a mistake: Docker would make its folder, and nothing would be run.
    if [ ! -f "examples/emitted/js/$name/package.json" ]; then
      echo "tools/test_emitted_js.sh: examples/emitted/js/$name is no package" >&2
      exit 2
    fi
    packages="$packages examples/emitted/js/$name/"
  done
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
if [ "$#" -eq 0 ]; then
  echo "two packages in one application"
  docker run --rm -v "$PWD/examples/emitted/js":/packages:ro -v "$PWD/tools/test_mounted_js.mjs":/test_mounted_js.mjs:ro \
    -v flow-npm-js:/npm-cache -e npm_config_cache=/npm-cache -e npm_config_update_notifier=false "$JS_IMAGE" sh -c \
    'for name in fading-echo-express order fading-echo-hono loan-approval; do
       cp -R "/packages/$name" "/tmp/$name" && (cd "/tmp/$name" && npm install --no-audit --no-fund --no-package-lock --loglevel=error >/dev/null) || exit 1
     done
     node --test /test_mounted_js.mjs'
  echo "a body, judged by its examples"
  docker run --rm -v "$PWD/examples/emitted/js/corpus-check":/package:ro -v "$PWD/examples/bodies/js":/bodies:ro \
    -v "$PWD/tools/test_judged_js.mjs":/test_judged_js.mjs:ro -v flow-npm-js:/npm-cache -e npm_config_cache=/npm-cache \
    -e npm_config_update_notifier=false -e JUDGED_PACKAGE=/tmp/package -e JUDGED_BODY=/bodies/check-claim.js "$JS_IMAGE" sh -c \
    'cp -R /package /tmp/package && cd /tmp/package && npm install --no-audit --no-fund --no-package-lock --loglevel=error >/dev/null && node --test /test_judged_js.mjs'
fi
