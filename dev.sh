#!/bin/sh
# Runs a command in the toolchain container with this folder mounted, keeping the build cache in a volume. A worktree names its own with FLOW_LAKE, so that two builds never share one.
#   ./dev.sh lake test
set -e
cd "$(dirname "$0")"
docker build -q --target toolchain -t flow-toolchain . >/dev/null
exec docker run --rm -v "$PWD":/src -v "${FLOW_LAKE:-flow-lake}":/src/.lake -w /src flow-toolchain "$@"
