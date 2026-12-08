# Independent area-19 audit for the two branching heptominoes

Tested targets are Sicherman t7-31 `#.../#.../####/.#..` and t7-107 `.#../####/.#../.#..`. This report is a reproducible computational exclusion, complementary to the Lean positive witnesses. Do not cite exhaustive coverage in Lean solely from the 77-leaf module.

## Exact reduction

In a positive distinguishing frame of area 19, the target copies occur exactly twice. A target maximum of one is impossible: the whole frame is a distinct exact-one rival unless congruent to the target, and then a connected six-cell deletion has the same maximum one. Three target copies require 21 cells. Each connected one-cell deletion produces a six-cell shape with at least two copies and cannot tie; it must pack three times. Three disjoint copies of any fixed mandatory donor occupy 18 cells, so the frame consists of those copies and one spare cell.

The edge-contact graph on the three copies and spare cell is connected. Starting from a donor, its other vertices can be ordered so each subsequent object touches the prefix. The only orders for the last three objects are donor-donor-spare, donor-spare-donor, and spare-donor-donor. The program explores all three. Every touching translated orientation is generated: one of its occupied points must land in an open cell on the current perimeter; choose that point and that perimeter cell, which fixes the translation. The code rejects overlaps and quotients by D4 and translation after each stage. Congruence preserves valid extensions, so the quotient cannot omit an actual frame. The orientation generator uses quarter turns and reflection.

The specified target and donor tests enumerate translated, oriented placements anchored at their lexicographic first cell and solve exact set packing by bit mask. In each residual frame, the alternative verifier enumerates connected subsets directly by adjacent-cell growth (no catalogue of all rivals). It computes actual exact two: disjoint pair exists, no disjoint triple exists. No rival with more than nine cells can pack twice in 19. Rivals of sizes seven, eight, nine cannot pack three times by area, and exact tests for smaller rivals are explicit.

## Independent donor counts

Donor indices in this folder are local, in coordinate lexicographic order. Donor geometry is printed in each stderr log.

| Target | Fixed donor | D4 frame classes | Target pairs | All donor triples, no target test | Target pairs and all donor triples | Distinguishing |
|---|---:|---:|---:|---:|---:|---:|
| t7-31 | 0 | 303,621 | 23,605 | 0 | 0 | 0 |
| t7-31 | 1 | 167,819 | 19,457 | 0 | 0 | 0 |
| t7-31 | 2 | 195,039 | 18,396 | 0 | 0 | 0 |
| t7-107 | 0 | 227,263 | 4,099 | 78 | 77 | 0 |
| t7-107 | 1 | 14,183 | 2,178 | 78 | 77 | 0 |

Thus for t7-31 the three deletion requirements already conflict, even without the target-pair assumption. Pairwise intersections of the mandatory deletion-family sets are 416 (0 and 1), 145 (0 and 2), and 133 (1 and 2), but there is no three-way intersection.

Both t7-107 runs give exactly the same 77 coordinate frames and the same concrete rival and markers for each. In the selection order preferring sizes 8, 7, and 9, these rivals consist of 6 size-five, 26 size-six, 13 size-seven, and 32 size-eight shapes. `verify_leaf_data.py` checks every coordinate frame/target/marked rival and exact maximality in a third, explicit-placement geometry route; it does not prove C++ family coverage.

## Reproduction

From this directory:

    g++ -O3 -std=c++20 area19_alt.cpp -o area19_alt
    for t in 0 1; do
      for d in 0 1; do
        ./area19_alt "$t" "$d" 19 > "t${t}_d${d}.out" 2> "t${t}_d${d}.log"
      done
    done
    ./area19_alt 0 2 19 > t0_d2.out 2> t0_d2.log
    python3 verify_leaf_data.py

Every rival report line is `TIE F <frame> R <rival> A <first copy> B <second copy>`. `gen_leaves.py t1_d1.out` emits the corresponding Lean declaration of 77 concrete leaves. The independent coverage arguments above pertain to the C++ enumeration; the public Lean proof of the minimum combines an independent compact computation and a formal coverage theorem; it does not assume the C++ output is complete.
