#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the prebuilt mathlib and dependency .olean directories}"
LEAN="${LEAN:-lean}"
BUILD=$(mktemp -d)
trap 'rm -rf -- "$BUILD"' EXIT
mkdir "$BUILD/CoreProof"
export LEAN_PATH="$BUILD:$LEAN_PATH"
"$LEAN" --version
for m in GridIsland CoreArithmetic ProfileAccounting MaximalProfiles; do
  "$LEAN" -j1 -o "$BUILD/CoreProof/$m.olean" "CoreProof/$m.lean"
done
"$LEAN" -j1 CoreProof.lean
