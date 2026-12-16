# Further independent nine-point exclusions and verified partial checkpoints

2026-12-16. These are new exact full-domain geometric exclusions, using the already archived Geo16C, Lens72, anchor-promotion, and promoted energy secant proof. The proof and domain enclosures are those in the earlier ninepoint-full-domain-2026-12-16 package, and the generator is the same root-recomputing resumer used for checkpoint-closure-2026-12-16. Both packages are required as mathematical provenance. The exact checkers included here reconstruct all root intervals and check coverage and strict leaf margins using only the Python standard library.

| graph6 | status | nodes | excluded leaves | open leaves |
|---|---|---:|---:|---:|
| H?bef`w | complete | 2299 | 1150 | 0 |
| H?bFf_{ | complete | 311 | 156 | 0 |
| H?bbf`w | partial | 2391 | 1186 | 10 |
| FCpb_ | partial | 19447 | 7048 | 2676 |

Complete trees have both raw rational LP-dual and compact integer-matrix certificates, each freshly independently checked. Partial trees have verified rational exclusion leaves but explicit open nodes. No claim of full exclusion for the latter is made. In particular FCpb_ is not closed: the relaxation has many unresolved small boxes; a stronger inequality or finer enclosure is needed, not simply marking them as excluded. The previous seven complete order-nine types, two closed in checkpoint-closure-2026-12-16, and these two yield eleven distinct complete order-nine types and 6214 exact exclusion leaves. The original Dots 87/56 graph-ID correspondence, C7 and C9 full domains, and all other outstanding cases remain missing. No global kissing-number bound improvement, external review, or Lean formalization is claimed.

## Replay

Run `python replay.py` (Python standard library, assertions enabled). The script verifies SHA-256 hashes, complete raw and compact certificates, and explicitly partial trees. The search source requires NumPy and SciPy only for discovery. No numerical solver status is accepted as proof. File names use graph6 hexadecimal encoding for portability. To resume a partial tree, copy its JSON into the discovery directory under its original graph6 file name with backticks replaced by hyphens, then run `python exact_lp_recover.py '<graph6>' 20000 150 resume`.

## Repository archive

Run `python reassemble.py` to reassemble the 8 binary chunks, extract the hash-verified ZIP, and run `python replay.py` inside the extracted directory. Each uploaded Git blob SHA-1 was compared with the local archive manifest before the commit.
