# Certified restrictions on still-open nine-vertex graphs

These are partial results for 41-point kissing codes with 16 exact antipodal pairs in dimension five. They add no full graph exclusion to the [148-class archive](../16-pair-certificate-recovery-2026-12-16/).

- **Historical #134** (graph6 H?bbf followed by a backtick and W): the designated bridge has dot product below −0.966 (35,159 exact leaves).
- **Nine-cycle:** the smallest deep-edge magnitude is in (0.720, 0.775) and the largest exceeds 0.847. The upper bound uses 32,533 exact leaves and 2,171 label checks.
- **Nine-cycle:** the anchor signature +0−+0−+0− at threshold .470 is excluded throughout the original C9 domain (8,642 exact leaves and 691 labels).
- **Nine-cycle:** the mixed second moment tr(Tρ) is greater than 2.0334, by exact scalar inequalities.

## Reproduce

Use `python3 reassemble.py` (or `--download` if you need to retrieve the parts from GitHub). Extract the bridge separately from the C9 files:

```sh
mkdir -p bridge c9-checks
tar -xf K5-Bridge-966.tar -C bridge
(cd bridge; sha256sum -c SHA256SUMS; python3 -B -S verify_bridge.py)
for f in K5-C9-*.tar; do tar -xf "$f" -C c9-checks; done
cd c9-checks
(cd c9; g++ -O3 -std=c++20 energy.cpp -o energy; python3 -B cap.py)
python3 -B spectral/verify_schur9.py
(cd cap775; sha256sum -c SHA256SUMS; python3 -B -S replay.py)
(cd fullA720; sha256sum -c SHA256SUMS; python3 -B -S replay.py)
(cd c9mom; sha256sum -c SHA256SUMS; python3 -B -S check.py)
```

The common Geo16C and Lens72 premise is replayable in the 148-class archive or the sibling 17-pair proof. The separate `depth_matching.py` is an exact C9 dynamic-programming supplement using the cap775 result. In `bridge-words/`, the spectrum of remaining graph types is audited independently of the geometric certificates. A bridge need not be a graph cut edge or an exact antipodal pair.
