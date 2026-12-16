# Nine residual vertices with 16 exact antipodal pairs

This draft independently excludes **148 of the 170** candidate deep-graph classes for a 41-point code with sixteen exact antipodal pairs. It is not a full exclusion of the 16-pair branch or a proof of the five-dimensional kissing number.

- Main volumes: 143 closed interval trees (158,184 leaves) and one analytic figure-eight exclusion (recovery ID 201); 144 distinct graph6 labels.
- First supplement: recovery ID 214, 3,736 exact leaves.
- Second supplement: recovery IDs 212 and 222, 14,481 exact leaves total.
- Third supplement: recovery ID 221, 18,153 exact leaves.
- Union: 147 closed interval trees, 194,554 exclusion leaves, plus the analytic figure-eight. The shared C5 certificate (10,019 leaves) is counted separately.
- The remaining 22 recovery IDs are 200, 202, 204, 205, 206, 208, 223, 224, 225, 226, 235, 239, 240, 249, 259, 260, 265, 269, 302, 304, 309, and 331. ID 200 is (C_9). ID 331 is historical #134. Neither is excluded by this archive.

Stable graph6 labels and explicit isomorphisms are verified against the 170-class census. The 11 graph classes independently archived elsewhere in the draft are already contained in the union, not an extra 11 exclusions. The rebuilt graph IDs do not automatically identify all original historical certificates.

## Replay

```sh
python3 reassemble.py
for part in Kissing5-16pairs-*.tar; do tar -xf "$part"; done
cd Kissing5-16pairs-144
python3 -B replay.py 3
python3 -B tight/verify_addon.py --only-extra
python3 -B more/verify_addon.py --only-extra
python3 -B foxtrotC/verify_addon.py --only-extra
```

All twelve TAR volumes unpack under the same top-level directory. These volumes are ordinary TAR, not gzip archives. Each tree inside is XZ compressed. If you have only the small files `reassemble.py` and `manifest.json`, use `python3 reassemble.py --download` to collect and verify the chunks. Replaying geometry requires Python 3.10+, SymPy, and a C++20 compiler with 128-bit integer support; the finite trees need only Python's standard library, with assertions enabled.

This round's [17-pair archive](../c7-full-reconstruction-2026-12-16/) handles a separate branch. The full exclusions in this package require no numerical solver and assume no symmetry.
