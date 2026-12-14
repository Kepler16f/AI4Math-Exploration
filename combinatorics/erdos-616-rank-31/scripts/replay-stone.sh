#!/usr/bin/env bash
# Replay the separately distributed upstream certificates (not a Lean proof).
set -euo pipefail
pinned=b8ae5f522b0b09efde8330a20f97182941fa734c
base=https://raw.githubusercontent.com/blakestone-x/math/$pinned/Erdos-616-rank-31
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
cd "$dir"
while read -r blob file; do
  curl -fsSL --retry 2 --max-time 60 "$base/$file" -o "$file"
  test "$(git hash-object "$file")" = "$blob"
done <<'MANIFEST'
95131f93430284fd3e29943a822cdb715996ddee check.cpp
7cceaf42aca6d00aea57308248237876f4ce1cd7 pivots.cpp
9eebabd11b367a695bdea00750d009253998b081 fano.py
c70cab8a8cea203c67d400d6545e4266bdabc74a fan_audit.py
71ec6242f237b73a7441bf9d85d4852c9c220040 proof.events.gz
1147273e456bd4bcfc99aba4e647803cafd1f7bc final-results.txt
MANIFEST
gzip -dc proof.events.gz > proof.events
echo 'd67a2eaeceae609ada9c2200aa5291331d36594d7bcf32c4e7d1ea7070b219e3  proof.events' | sha256sum -c
"${CXX:-g++}" -std=c++17 -O2 -D_GLIBCXX_ASSERTIONS -fno-strict-aliasing -fwrapv pivots.cpp -o pivots
./pivots < proof.events > observed.txt
cmp observed.txt final-results.txt
python3 fano.py
python3 fan_audit.py
echo "Pinned Stone replay completed."
