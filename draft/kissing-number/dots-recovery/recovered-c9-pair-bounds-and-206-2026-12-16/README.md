# Recovered five-dimensional kissing-number certificates

This release restores executable evidence, not the general five-dimensional
kissing number. The [149-class ledger](../16-pair-addendum-149-2026-12-16/)
still excludes 149 of 170 eligible nine-vertex graphs for 41 points with
exactly sixteen antipodal pairs. The other 21 are open, not known lost
full exclusion certificates. The [17-pair branch](../c7-full-reconstruction-2026-12-16/)
already has a separate complete replacement proof.

Run `python3 reassemble.py` from a checkout, or supply `--download`
to fetch missing proof volumes from the repository. The script checks
each chunk and the complete file. Unpack each tar file in a separate
directory.

- **42-point bound (complete pair-count restriction):** a hypothetical
  42-point code has at most fourteen exact antipodal pairs. The 16-pair
  and 15-pair exclusions replay separately, with a 12-point three-point
  polynomial certificate for the latter. Run `sh replay-42-cap14.sh`
  under the extracted Kissing5-recovery directory. This does not rule out
  42 points with fewer pairs.
- **Nine-cycle historical replay:** `sh replay-c9.sh` regenerates and
  verifies the window .720 < minimum deep-edge depth < .780 with 55,330
  exact leaves and 2,171 pressure labels. This older upper endpoint has
  since been [strengthened to .775](../16-pair-certified-intervals-2026-12-16/).
  Separate C9 trees restrict four local Gram boxes and certify Fourier
  trace away from the upper modes; see their individual README files.
- **Global matching and squares:** `match/Match19.md` and
  `square/Square.md` document the reconstruction. Any hypothetical
  41-point code has 19 disjoint strict-deep pairs, and such a matching
  forces three vertex-disjoint alternating squares. Replay commands are in
  the method notes. These global constraints are not a 41-point exclusion.
- **Graph 206 (partial):** the planar strip, local matrix pressure, and
  additional depth comparisons are in `g206/`. See PairDepth206.md for
  the new individual and joint middle-edge restrictions and Planar206.md
  for the full planar-strip replay. The seventh-graph prerequisite is
  available in the [17-pair archive](../c7-full-reconstruction-2026-12-16/).
