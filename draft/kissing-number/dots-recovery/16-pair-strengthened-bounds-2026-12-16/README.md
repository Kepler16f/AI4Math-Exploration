# Stronger exact restrictions on the open 16-pair branch

None of these scoped certificates excludes an additional entire graph. See the [149-class checkpoint](../16-pair-addendum-149-2026-12-16/) for the latest full-graph count.

- **Historical #134:** the new interval tree excludes depths from .966 through .970 for the designated deep pair (23,335 exact leaves and 26 pressure rows). Combined with the [prior cutoff](../16-pair-certified-intervals-2026-12-16/), its depth must exceed .970.
- **Graph 309:** the designated graph6 edge (3,7) must have depth greater than .925 (6,907 exact leaves). This replaces the weaker cutoff in the 149-class packet, not a full exclusion.
- **Nine-cycle:** every second-neighbor dot exceeds .300 and every third-neighbor dot lies in (−.470,.200); the weakest deep-edge magnitude remains in (.720,.775). Its minimal weighted quartic energy is below .1575 and the 16-anchor frame is bounded by 4.668 I. All stated bounds follow from the retained trees.
- **Uniform near-antipode exclusion:** after using the exact 17-pair certificate robustly, any two among the nine residual points satisfy x·y > −1 + 5.8×10⁻¹². This is an upper-end gap valid for every attachment pattern, but does not close the bridge interval between the lower bound and the gap.

## Replay

Run `python3 reassemble.py` (or add `--download` when chunks are not yet local). Extract each TAR archive and follow its included README. The C9 lag and frame results build on the already archived [cap and pressure prerequisites](../16-pair-certified-intervals-2026-12-16/). The polynomial/geometry input Geo16C and Lens72 is the v11/lens3 check preserved in the [full C7 archive](../c7-full-reconstruction-2026-12-16/).

For the uniform near-antipode exclusion, extract the complete C7 archive and run its replay first; then run `python3 -B stable/verify.py /path/to/C7-Full-2026-12-16`. The robust transfer and exact scalar margins are in `stable/`. This is a rigorously scoped result, not an unrestricted 16-pair exclusion.
