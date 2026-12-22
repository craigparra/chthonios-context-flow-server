#!/bin/sh
# Fails if anything under Flow/ is assumed and not proved: a sorry, an admit, a new axiom, or a theorem that
# depends on more than Lean's three standard axioms.
set -e
cd "$(dirname "$0")"
if grep -rnE '\b(sorry|admit)\b|^[[:space:]]*axiom\b' Flow/ --include='*.lean' | grep -v 'Flow/Theorems/Audit.lean'; then
  echo "audit: found sorry, admit or axiom" >&2
  exit 1
fi
out=$(lake env lean Flow/Theorems/Audit.lean 2>&1)
echo "$out"
if echo "$out" | grep -q "error"; then
  echo "audit: Audit.lean didn't compile" >&2
  exit 1
fi
bad=$(echo "$out" | tr -d '\n' | sed 's/propext//g; s/Classical\.choice//g; s/Quot\.sound//g' | grep -oE "sorryAx|depends on axioms: \[[^]]*[A-Za-z][^]]*\]" || true)
if [ -n "$bad" ]; then
  echo "audit: a theorem depends on something it shouldn't: $bad" >&2
  exit 1
fi
echo "audit: clean"
