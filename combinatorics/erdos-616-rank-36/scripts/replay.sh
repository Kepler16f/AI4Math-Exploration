#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cxx=${CXX:-g++}
for name in local36 bare; do
    "$cxx" -std=c++17 -O3 -D_GLIBCXX_ASSERTIONS -ftrapv "$name.cpp" -o "$tmp/$name"
    "$tmp/$name" > "$tmp/$name.log"
    cmp "$name.log" "$tmp/$name.log"
done
cd AuditTrees
sha256sum -c SHA256SUMS
"$cxx" -std=c++17 -O3 -D_GLIBCXX_ASSERTIONS -ftrapv Independent.cpp -o "$tmp/independent"
"$tmp/independent" > "$tmp/independent.log"
cmp Replay.log "$tmp/independent.log"
python3 DamageTests.py "$tmp/independent"
cat "$tmp/independent.log"
