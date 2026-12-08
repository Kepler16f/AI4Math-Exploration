#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$(pwd)${LEAN_PATH:+:$LEAN_PATH}"
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" --version
for project in LiteralWitness LiteralSemantics PositiveSemantics PositiveWitnesses PositiveNegativeControls; do
    "$LEAN_BIN" -o "$project.olean" "$project.lean"
done
