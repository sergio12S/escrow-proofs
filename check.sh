#!/usr/bin/env bash
# Checks everything in this repository. Needs only elan: https://lean-lang.org/install
set -euo pipefail
cd "$(dirname "$0")"
lake build
said=$(lake env lean Check.lean)
echo "$said"
# Only the standard axioms may appear. This also catches sorry and native_decide.
[ "$(grep -c 'depends on axioms\|does not depend on any axioms' <<<"$said")" = 3 ]
if grep 'depends on axioms' <<<"$said" | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Quot.sound|Classical.choice'; then
  echo "An axiom that should not be there."; exit 1
fi
lake exe compare
echo "All good."
