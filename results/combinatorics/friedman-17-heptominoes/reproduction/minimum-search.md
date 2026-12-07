# Four heptominoes: minimum-area search and reproducibility

A frame and a target are finite nonempty edge-connected sets of grid cells. A target
is distinguished at positive count k if its maximum number of disjoint congruent
copies is k and every other connected polyomino type has a different maximum. D4
rotations/reflections and arbitrary integral translations are allowed.

Targets are identified by the complete ASCII grid, with x increasing rightward and
y downward, both zero based:

| Search index | Label | Rows | Free-D4 sorted index |
|---:|---|---|---:|
| 0 | t7-31 | `#.../#.../####/.#..` | 60 |
| 1 | t7-86 | `#...#/#####` | 7 |
| 2 | t7-107 | `.#../####/.#../.#..` | 104 |
| 3 | Holed heptomino | `###/#.#/.##` | 42 |

## Forced donors

For any connected one-cell deletion Q of a seven-cell target P, k disjoint P copies
induce k disjoint Q copies; since Q is not congruent to P, its maximum must be at
least k+1. Maximum 1 cannot distinguish a seven-cell target: the frame itself is a
competitor if not congruent to the target, and a nonempty connected six-cell
deletion is a competitor otherwise. Hence k>=2 and the frame's cardinality is at
least 6(k+1)>=18. At area 18, 19, or 20, k=2 and one fixed chosen deletion Q must
supply three disjoint copies of size 6. Thus the frame is their union with exactly
0, 1, or 2 further cells.

The search is exhaustive under these implications. Contract the three donor
copies and every filler cell to vertices; their edge-contact graph is connected.
Beginning with one donor, a spanning-tree traversal appends a copy or a filler
which meets some existing vertex across an edge. The program enumerates every
such append and rejects overlap. At each step it quotients by translations and
D4, which preserves all possible legal extensions. It selects one mandatory
deletion giving least two-donor frames, without restricting the final set of
identifying candidates.

For each frame the exact backtracking matcher tests two target copies (three
cannot fit), and three copies of **each** connected six-cell deletion. Remaining
frames are checked against every free connected type through nine cells. The free
type tables grow one adjacent square at a time, considering all eight
orientations and translations. No rival larger than nine can fit twice at area 18
or 19. At area 20, a hypothetical ten-cell rival with two copies contains a
connected eight-cell subshape. This subshape then packs exactly twice since
three copies would need 24 cells; it is not the seven-cell target and is tested
by the program. Thus the cutoff is also sufficient at area 20.

## Analytic exclusions at area 18

For a frame occupied by three copies of a hexomino D, define its defect by summing
`(-1)^(x+y)` over cells. D4 and translation send the defect of D to itself or
its negative. In both branching targets one connected deletion has defect zero,
and one has absolute defect 2:

| Target | Balanced: delete x,y | Imbalanced: delete x,y |
|---|---|---|
| t7-31 | (0,0) | (3,2) |
| t7-107 | (0,1) | (1,3) |

The balanced partition forces frame defect zero, while three values in {−2,+2}
have nonzero sum. These two targets cannot have distinguishing area-18 frames.
The U and holed target attain area 18 by independent explicit coordinate checks.

## Replay

The C++ file is standalone (C++20 standard library). On Linux, run:

```sh
g++ -O3 -std=c++20 exact-small-area.cpp -o hep_donor
./hep_donor 18
./hep_donor 19 0
./hep_donor 19 2
./hep_donor 20 0
```

Each STATS row contains: area, target index above, free heptomino ID, chosen
free hexomino ID, two-donor prefix count, final distinct canonical frame count,
frames with two target copies, frames passing all mandatory donor counts, then
the total number of distinguishing frames. Here are the completed rows through
area 19:

```text
STATS 18 0 60 20 79 6130   460     0   0
STATS 18 1 7  1  101 10045 152    152  12
STATS 18 2 104 33 22 668   77      0   0
STATS 18 3 42 15 86 6940   67     67   1
STATS 19 0 60 20 79 167819 19457   0   0
STATS 19 2 104 33 22 14183 2178   77   0
```

These finite negative checks are executable enumerations, not Lean theorem
statements. The Lean modules establish the universal area bound, the explicit
positive witnesses, and the exact minima for the two targets attaining 18.

The area-20 t7-31 run finished with this row:

```text
STATS 20 0 60 20 79 2516824 405293 122 7
```

An independent connected-mask Python solver has checked the chosen area-20
frame. Using the exact area-19 negative rows, and the analytic lower bound of
19 for the branching targets, the **four exact minima in order are
20, 18, 20, 18**. The area-20 certificates are positive Lean checks; their area-19
minimality exclusions are the separately reproducible C++ enumeration above.
