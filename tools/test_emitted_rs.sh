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
    sh -c 'rm -rf /work && cp -r /package /work && cd /work && cargo test --quiet' || exit 1
done
