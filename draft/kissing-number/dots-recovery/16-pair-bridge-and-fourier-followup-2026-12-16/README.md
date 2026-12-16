# Follow-up: bridge, nine-cycle Fourier blocks, and graph 206

These results are **partial**. The [149-class checkpoint](../16-pair-addendum-149-2026-12-16/) remains the complete graph-exclusion ledger (149/170, 21 open). No result here excludes a whole additional class.

- **Historical #134:** the closed depth interval [.970,.975] for the designated bridge is impossible. Together with the [earlier intervals](../16-pair-strengthened-bounds-2026-12-16/), its depth must exceed .975. This archive contains a complete replay with 38,954 leaves and 26 checked rows. A second synthesis with the same exact checker and row bank also passed (56,063 leaves); no upper-end closure is claimed.
- **Graphs #302, #304 and #309:** the named edge or edge orbit in each certificate must exceed depth .925. A second #302 archive raises its threshold to .94.
- **Nine-cycle:** no Gram matrix can be supported on any two real Fourier modes under the archived nine-cycle hypotheses. The proof includes quantitative constraints on low-mode mass and cross-block coupling. It does **not** exclude all rank-four Gram matrices or the whole nine-cycle.
- **Graph #206:** new exact structural inequalities from its pentagon and pendant paths constrain the edge magnitudes and weighted energy. This is not full coverage of its Gram domain.

## Replay

Run `python3 reassemble.py`, or `python3 reassemble.py --download` when only the script and manifest are available. The resulting TAR files are independent: extract each into its own directory to avoid overwriting a README or a verifier. Each contains its mathematical assumptions and replay commands. Geometry prerequisites and the earlier bridge and nine-cycle thresholds are in the [previous round](../16-pair-strengthened-bounds-2026-12-16/).

Run `python3 -B -S verify.py cut0975.src cut0975.gz .970 .975` inside `cut0975/`. The exact Fourier verifier is `python3 -B -S replay.py` in `fourier-blocks/`. For the analytic graph 206 packet use `python3 -B -S small206.py` in its extraction directory. Use Python 3 with assertions on.

## Verified robust transfer at the opposite endpoint

The separate `stable/` proof increases the explicit near-antipode exclusion: with sixteen exact antipodal pairs, any two remaining points satisfy (x\cdot y>-1+6\times10^{-10}). The proof checks a strengthened Geo16C+ bound and wider four-point predicates, then transfers the existing exact 17-pair exclusion. To reproduce, use a previously replayed extraction of the [C7 archive](../c7-full-reconstruction-2026-12-16/) as input: `python3 -B stable/verify.py /path/to/C7-Full-2026-12-16` (requires C++20 and the earlier archive's Python dependencies). Together with the .975 cutoff this only confines the #134 bridge; it does not exclude it.
