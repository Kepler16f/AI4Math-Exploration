# Complete recovery of two nine-point graph checkpoints

2026-12-16. These two complete certificates extend the partial trees in repository commit a64c49d995ccf1e7c7347d749c3161dc21ae51c8. They use exactly the same necessary inequalities, geometric root enclosures and closed-box splitting as that archive (see ../ninepoint-full-domain-2026-12-16/README.md and its internal proof note). This is independent reconstruction, not retrieval of Dots' original leaf trees.

| graph6 | previous excluded | complete excluded | nodes | open |
|---|---:|---:|---:|---:|
| H?bfbPw | 384 | 888 | 1775 | 0 |
| H?rDf_{ | 632 | 1214 | 2427 | 0 |

Fresh execution completed both checkpoint trees. The exact raw rational verifier and independent integer-positive-definite compact verifier both passed all 2102 leaves. They reconstruct root bounds from the graph and check the full tree and every strict exclusion margin, without a numerical solver. The smallest compact integer margins are 1509304287245888000 and 103639383580320000 respectively. The numerical discovery code is included; it differs from the old resumer only by recomputing root bounds with the exact checker instead of reading edge_caps.json. All earlier proof premises (Geo16C, Lens72, anchor promotion) are unchanged.

## Replay (Python standard library, assertions enabled)

    python replay.py

The generator additionally requires NumPy/SciPy. Raw and compact trees are losslessly preserved under safe hexadecimal filenames. The archive is a proof of these two graphs only. Nine full order-nine classes are now independently certified across the two rounds. The original historical 87/56 mapping, remaining order-nine exclusions, and unrestricted C7 and FCpb_ exclusions are still missing. No global kissing-number improvement or Lean formalization is claimed.

## Repository archive

Reassemble the 14 binary chunks with `python reassemble.py`, extract the verified ZIP, and run `python replay.py` in the extracted directory. Each chunk's returned Git blob SHA-1 was checked against the local archive manifest before committing.
