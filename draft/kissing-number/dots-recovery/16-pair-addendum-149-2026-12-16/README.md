# Additional full exclusion of graph 265 and certified near-antipodal reductions

This is a supplement to the [148-class base](../16-pair-certificate-recovery-2026-12-16/). Graph 265 now has a complete exact exclusion (40,759 leaves). The union is **149/170** full graph classes: 148 interval trees with 235,313 leaves, plus the independent analytic graph 201. The remaining 21 are the nine-cycle, graph 206, and the same 19 attached-seven-cycle bridge types. The overall 16-antipodal-pair branch is still open.

## Exact replay

```sh
python3 reassemble.py
# Extract both ExtraD volumes into the same parent as the preceding base volumes.
for f in Kissing5-16pairs-ExtraD-*.tar; do tar -xf "$f"; done
(cd Kissing5-16pairs-144; python3 -B residue/verify_addon.py --only-d)
```

Use `--only-d` when the base and earlier supplements have already been replayed. Consult their README for the clean full rerun. Add `--download` when invoking reassemble.py if you have only the manifest and script, not the chunks.

## Additional partial results (not counted as full graph exclusions)

The universal-promotion certificate applies to any of the nine residual pairs, without an attachment-pattern assumption. If a pair has product at most −0.999758, the remaining seven residuals necessarily induce a strict deep seven-cycle. At more extreme depth it verifies cycle lag and mixed-energy prerequisites, not final exclusion. Extract the archive and run:

```sh
tar -xf K5-Bridge-Universal-Promotion.tar
(cd universal; sha256sum -c SHA256SUMS
 python3 -B -S Vernier.py
 for q in b c eta frame; do python3 -B -S verify_cycle.py "$q" "$q.gz" || exit 1; done)
```

A separate standalone scoped tree excludes bridge magnitudes up to .89 in graph 309 (1,861 exact leaves, not a whole-class exclusion):

```sh
tar -xf K5-309-FarBridge-1861.tar
(cd far309; sha256sum -c SHA256SUMS; python3 -B -S replay.py)
```

Use Python 3 with assertions enabled, and the shared Geo16C and Lens72 / five- and seven-vertex premises linked in the earlier recoveries. Numerical discovery is not trusted by any checker.
