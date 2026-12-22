#!/usr/bin/env bash
# Checks the flows stored in a namespace of a Chthonios server.
#
#   tools/check-stored.sh <base> <namespace> [flow check options, such as --json or --bound 4]
#   tools/check-stored.sh http://127.0.0.1:18080/iac context-flows
#
# It reads the Flow, Node and Edge resources and their Statements, turns them into the file `flow check` reads, and
# checks that file with the Lean program in the image chthonios/context-flow-server:local (build it with
# `docker build -t chthonios/context-flow-server:local .`). It exits as `flow check` does: 0 when every flow is sound
# or open, 1 when one is unsound, 2 when the file can't be loaded. It exits 3 when the stored graph can't be read,
# is malformed or holds no flows, and says why. It exits 64 when called wrongly.
set -euo pipefail
if [ $# -lt 2 ]; then
  echo "usage: tools/check-stored.sh <base> <namespace> [flow check options]" >&2
  exit 64
fi
here="$(cd "$(dirname "$0")" && pwd)"
base="$1"; namespace="$2"; shift 2
work="$(mktemp -d "${TMPDIR:-/tmp}/flow-stored.XXXXXX")"
trap 'rm -rf "$work"' EXIT
python3 -I "$here/flow_resources.py" --base "$base" --namespace "$namespace" > "$work/flows.json" || exit 3
# As this user, because the image's own can't read a private directory.
docker run --rm --user "$(id -u):$(id -g)" -v "$work:/work:ro" "${FLOW_IMAGE:-chthonios/context-flow-server:local}" check /work/flows.json "$@"
