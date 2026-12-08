# Prior work and boundaries

**Public-source recheck: 2026-12-07 UTC.** No publicly indexed earlier work
establishing the complete 108-case result and the four exact minimum areas
under this same criterion was located. This is a bounded search finding,
not an assertion of worldwide priority.

| Primary source | What is already known, and what is different here |
|---|---|
| [Friedman, July 2008](https://erich-friedman.github.io/mathmagic/0708.html) and [open problem 17](https://erich-friedman.github.io/mathmagic/unsolved.html#:~:text=In%20July%202008) | The all-size maximum-packing criterion is Friedman's. The original square-cell answers go through pentominoes; the present work addresses order seven, not the general problem. |
| [Earlier six-cell entry in this repository](https://github.com/Kepler16f/AI4Math-Exploration/blob/0b8f9097762617d208bf13c3a5a7604210fb4f81/results/combinatorics/friedman-17-hexominoes/reproduction/baseline/README.zh.md) | The published plane-tiler construction already covers 104 heptominoes. This entry closes the four missing cases, gives their exact minima, and supplies a single Lean proof for all 108, including explicit tiling certificates and a uniform area bound. |
| [Friedman, September 2009](https://erich-friedman.github.io/mathmagic/0909.html) | Unique *arrangements for a given shape* in rectangles, rather than an identifying packing count across different shapes. Of 135 decoded diagrams in the first heptomino rectangular table, six depict the four targets of this work; each has a different-size rival of the same exact maximum, as checked below. |
| [Friedman, August 2011](https://erich-friedman.github.io/mathmagic/0811.html) | The main heptomino table compares only shapes of equal size in rectangles. Its 7C (t7-86) has exact count one in a 2×9 rectangle, tied by the whole rectangle. Its 7X (t7-107) has exact count two in a 5×8 rectangle, tied by a 5×4 rectangle. The all-size rectangular examples in the later section stop at pentominoes. |
| [Kaplan](https://cs.uwaterloo.ca/~csk/heesch/unmarked.pdf#page=1), [Myers](https://www.polyomino.org.uk/mathematics/polyform-tiling/#polyominoes), [Sicherman](https://sicherman.net/nrectcover/index.html) | Prior plane-tiling classifications, Heesch numbers, and rectangle covering results; these establish identities or compare other geometric conditions. The four target shapes and names are not new. |
| [Friedman, January 2008](https://erich-friedman.github.io/mathmagic/0108.html) and [near-miss packing discussion](https://math.stackexchange.com/questions/3958842/how-good-can-a-near-miss-polyomino-packing-be) | The former minimizes fully tiled square-annulus frames; the latter optimizes plane packing density, including the same four non-tilers. Neither measures the cross-size identification criterion. |
| [Balanced heptomino squares](https://github.com/retortpasta/balanced-heptomino-squares) | Concerns Friedman's problem 15, equal filled counts along rows/columns, not the problem 17 criterion. |

## Six overlap checks in the September 2009 primary table

| Original figure | Target | Exact count | Different-size rival with the same exact count |
|---|---|---:|---|
| `7-6x5-3a.gif` | Holed | 3 | 2×4 rectangle |
| `7-7x5-4l.gif` | t7-31 | 4 | Plus pentomino |
| `7-8x4-3c.gif` | t7-31 | 3 | Plus pentomino |
| `7-10x3-3a.gif` | t7-86 | 3 | Straight hexomino |
| `7-10x5-6g.gif` | t7-31 | 6 | Plus pentomino |
| `7-11x4-4d.gif` | t7-107 | 4 | Straight hexomino |

An exact row-profile dynamic program checks both maxima in each rectangle.
An additional [second-table example](https://erich-friedman.github.io/mathmagic/0909/7-6x6-4n.gif), t7-31 in a 6×6 rectangle, has exact count four, tied by a 3×3 square.
These checks compare the published rectangular examples, not every result
that could in principle be obtained from the older investigations.

## Search coverage

Search combinations included “heptomino” with “distinguishing frame”,
“uniquely packed regions”, “packing number”, “Friedman”, and the four target
identifiers. We checked the related Math Magic primary pages, indexed GitHub
code and README text, GitHub repository/issue/commit results, arXiv,
Crossref, DataCite/Zenodo indexing, MathOverflow, Math Stack Exchange and
recreational archives. GitHub's unauthenticated code API and portions of
registry/commit search were restricted or timed out; indexed searches are
not a substitute for exhaustive access. The search cannot exclude
unindexed, private or differently described work.
