#!/bin/sh
# Builds the program and the tests again after a change to a text under Emit/Js/runtime. The program holds those
# texts from when Emit.Js.Runtime was built, and Lake doesn't see a change to one, so that module is built again
# here. The container is first held to the sizes the machine has: a build right after an edit once read a file's
# new text cut at its old length. `lake test` fails when a built text differs from its file.
#   tools/build_js.sh
set -e
cd "$(dirname "$0")/.."
touch Emit/Js/runtime/*
sleep 2
want="$(cat Emit/Js/runtime/* | wc -c | tr -d ' ')"
./dev.sh sh -c "
  got=\"\$(cat Emit/Js/runtime/* | wc -c | tr -d ' ')\"
  if [ \"\$got\" != \"$want\" ]; then
    echo \"tools/build_js.sh: the container sees \$got bytes under Emit/Js/runtime, and the machine has $want. Run it again\" >&2
    exit 1
  fi
  rm -f .lake/build/lib/lean/Emit/Js/Runtime.* .lake/build/ir/Emit/Js/Runtime.*
  lake build flow tests"
