#!/bin/sh
# Runs the generated tests of each golden Rust package under examples/emitted/rs, in the image that holds Rust's
# tools. Nothing is installed on this machine. Each package is copied inside the container before it is built, so
# no target folder and no Cargo.lock is ever written into a checked-in package. The crates are fetched and built
# once: the volume flow-cargo-rs holds what Cargo fetches, and flow-target-rs what it builds.
#   tools/test_emitted_rs.sh [package ...]
set -e
cd "$(dirname "$0")/.."
. tools/lang-images.env
if [ "$#" -gt 0 ]; then packages="$*"; else packages="$(ls examples/emitted/rs)"; fi
for package in $packages; do
  echo "examples/emitted/rs/$package"
  docker run --rm \
    -v flow-cargo-rs:/usr/local/cargo/registry -v flow-target-rs:/target -e "CARGO_TARGET_DIR=/target/$package" \
    -v "$PWD/examples/emitted/rs/$package":/package:ro "$RS_IMAGE" \
    sh -c 'rm -rf /work && cp -r /package /work && cd /work && cargo test --quiet || exit 1
      # What a judge runs, where the package has it: the mutation program is held to its own tests, and the examples
      # fail, every one, on bodies that are not written, which the tests above pass.
      if [ -f tests/judge/mutation.rs ]; then cargo test --quiet --example mutation || exit 1; fi
      if [ -f tests/judge/examples.rs ]; then
        cargo run --quiet --example examples > /tmp/said 2> /dev/null
        [ "$?" = 1 ] && tail -n 1 /tmp/said | grep -q "^{\"passed\": 0, \"of\": [1-9]" || { echo "the examples do not fail on bodies that are not written"; exit 1; }
        echo "examples: $(tail -n 1 /tmp/said | cut -c1-24)"
      fi' || exit 1
done
