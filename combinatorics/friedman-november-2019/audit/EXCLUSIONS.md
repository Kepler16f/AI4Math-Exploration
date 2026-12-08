# Two nonexistence results

The setting is [Friedman's November 2019 Math Magic problem](https://erich-friedman.github.io/mathmagic/1119.html).
The **degree** of a tile is the number of other tiles sharing at least one
unit side with it. A signature is **balanced** if each of its indicated
degrees occurs the same positive number of times and there are no other
degrees. All rectangles here are finite, and all placements are integral
translations of rotations and reflections of the prototile. Contact at a grid
vertex is not adjacency.

## Straight pentomino: no degrees confined to \(\{3,4\}\)

**Theorem.** If \(n\ge5\), no rectangle admits a tiling by straight \(n\)-ominoes
in which every tile has degree 3 or 4. In particular the straight pentomino
cannot have balanced signature \(\{3,4\}\).

The distinct neighbours of a straight bar on its four sides are disjoint.
Indeed, a parallel bar on a long side lies in another grid line, and one on an
end lies on the same line. A perpendicular bar on an end occupies a line
strictly beyond the bar, whereas a perpendicular bar on a long side meets a
line through one of its cells. A perpendicular bar cannot meet both long sides
without overlapping the bar, and no straight bar can straddle its two ends.

Place a horizontal bar at the lower-left corner, using \((0,0)\) through
\((n-1,0)\). Suppose the horizontal dimension exceeds \(n\). There is one
right-end neighbour, so the \(n\) cells above it in row 1, if that row exists,
must meet exactly two or three bars. If the first horizontal bar covering any
of those cells starts at column 0 it accounts for all \(n\) cells, which gives
degree 2; if none covers these cells they lie in \(n\) distinct vertical bars,
giving degree \(n+1\). The first such horizontal bar must therefore start at
column \(s=1\) or \(2\). The \(s\) preceding vertical bars start in row 1:
row 0 in those columns is occupied by the corner bar. A one-row rectangle has
an end bar of degree at most 1, and was implicitly excluded here.

* If \(s=2\) and the height is at least \(n+2\), the vertical bar in column 1
  meets two end neighbours, a left neighbour, and at least two distinct
  neighbours on its right (the row-1 horizontal bar and at least one different
  bar above it). Its degree is at least 5.
* If \(s=1\) and the height is at least \(n+2\), the vertical bar in column 0
  has two end neighbours. Therefore the cells in column 1, rows
  \(2,\ldots,n\), must share a single neighbour, in addition to the horizontal
  neighbour in row 1. That neighbour is vertical, starts in row 2 and ends in
  row \(n+1\). If the height is at least \(n+3\), it has two end neighbours,
  two distinct left neighbours and a right neighbour, again impossible.

These arguments, after interchanging the axes if necessary, exclude both
dimensions at least \(n+3\). If the shorter dimension is below \(n\), all bars
are parallel; synchronizing the starts from the boundary in each row or column
gives a grid of bars with a corner degree at most 2. If the shorter dimension
is \(n\), take a corner bar. A bar spanning the width has no end neighbours.
On its inward side either a horizontal bar occupies the entire row or \(n\)
distinct perpendicular bars meet it (or there is no inward side); none
produces degree 3 or 4. A bar running along the greater dimension would force
a perpendicular predecessor starting in row 1 by the preceding argument, and
it would not fit in thickness \(n\).

It remains to consider a shorter dimension \(n+1\) or \(n+2\). If the larger
dimension is at most \(n+2\), divisibility of the area by \(n\) fails: the
possible residues are \(1,2,4\). Otherwise a corner bar cannot run along the
shorter dimension, because then its inward dimension is at least \(n+3\).
Orient the board so the corner bars run horizontally and the shorter
dimension is the height. In height \(n+1\), the first vertical predecessor
reaches the opposite corner, forcing the forbidden orientation there. In
height \(n+2\), shift 2 has already been ruled out. With shift 1 the vertical
bar in column 0 occupies rows 1 through \(n\), and the forced vertical bar in
column 1 reaches row \(n+1\). The upper-left corner can belong to neither a
vertical nor a horizontal bar without overlap. This proves the theorem.

As a second proof for the straight pentomino, a physical tiling projects
to a covering of the lower-left \(\min(w,7)\times\min(h,7)\) window,
in the board whose dimensions are clipped at 12. All selected bars have
a cell in the window, so any of their cells has both coordinates at most
\(6+4=10\), and each physical halo cell has coordinates at most 11.
Clipping therefore loses neither a selected bar nor a relevant halo cell.
When branching at the first uncovered window cell in row-major order,
only the two bars starting at that cell can survive the overlap test:
an earlier anchor of either orientation is in the window and occupied.
The known degree can never decrease, and it is final when the entire
halo is covered. Reject a branch when a known degree exceeds 4, or when
a completely covered halo has degree below 3. The independent replay
checks the 144 possible positive clipped dimensions, rejecting all
within 4,209 recursive states in total. This calculation is independent
of the geometric proof for all \(n\ge5\). The Lean projection file uses
all legal anchors rather than relying on the row-major simplification
and explicitly separates its finite-check premise.

## \(L\)-pentomino: no balanced signature \(\{4,6\}\)

**Theorem (finite exhaustive verification).** A rectangle cannot be tiled by
the free \(L\)-pentomino with balanced signature \(\{4,6\}\).

Let \(w\le h\) be the dimensions. The two degree multiplicities are equal and
each tile has area 5, so \(10\mid wh\). A degree-6 vertex has at least six
distinct neighbours, so the area is greater than 30.

Here is the exact finite reduction. In a window of size \(c\times k\) at the
lower-left corner, enumerate nonoverlapping placements until every window
cell is covered. For the wide case we use \(c=k=19\) in an ambient
\(26\times26\) box. For \(1\le w\le25\), we take \(c=w\), the indicated
height \(k\) in the table below and ambient size \(w\times(k+7)\).
The ambient vertical extent is clipped to the real height only for the
small, whole-board residual tests.
Two cells in a given \(L\)-pentomino differ in either coordinate by at most 3.
Thus any selected tile meeting the window, its side-neighbour cells, and any
candidate tile covering one of these side-neighbour cells can extend beyond
the window by at most 3, 4, and 7 cells, respectively, in the sense that the
corresponding coordinate bounds are \(c+2,c+3,c+6\) (and similarly in the
other direction). The ambient dimensions therefore retain every placement
used in the test and every halo cell of every selected tile from any genuine
completion. A given wall is used only where it is a true wall or beyond this
relevant region.

At each stage, branch over all nonoverlapping orientations and translations
at one uncovered window cell. Every true completion extends one of those
branches. For a selected tile \(T\), let \(d\) count its distinct currently
placed neighbours and let \(r\) be the number of its uncovered halo
cells (those side-neighbour cells in the ambient board, excluding the tile
itself). A new neighbour covers at least one and at most five such cells.
Its final degree lies in
\[
[d+\lceil r/5\rceil,d+r].
\]
Reject if this interval contains neither 4 nor 6. A second rejection is
obtained from the masks of the possible new neighbouring placements:
keep their nonempty intersections with the \(r\) uncovered halo cells.
In a real completion the intersections of the new neighbours partition
those \(r\) cells. If \(B\) is a subset of the uncovered halo, put
\(M(\varnothing)=\{0\}\); for nonempty \(B\),
\[
M(B)=\bigcup_{U\subseteq B,\ U\ni \min B}
       \bigl(1+M(B\setminus U)\bigr),
\]
where \(U\) ranges only over the available nonempty masks. This recurrence
enumerates the possible block counts of *mask* partitions. Ignoring
possibly overlapping cells outside the halo can only increase the count
possibilities. Thus reject when neither 4 nor 6 is in \(d+M(B_{\rm all})\).
A positivity of the window search is not a proof of a tileable rectangle;
a negative is sufficient for the exclusion. The implementation may omit
the mask check on a branch, which only weakens pruning. The
parity-free search uses no seam-topological assumption.

The \(19\times19\) anchored search rejects, inspecting 3,663,138 states,
so both dimensions cannot be at least 26. The following prefix depths
are enough for the remaining widths; all 25 tests reject.

| Width \(w\) | Prefix height \(k\) |
|---|---:|
| 1–7, 9, 11, 13 | 6 |
| 8, 10, 12, 14–24 | 10 |
| 25 | 16 |

The residual boards \(w\le h<k+7\) with \(10\mid wh\), \(wh>30\) are
\[
\begin{split}
&(4,10),(5,8),(5,10),(5,12),(6,10),(7,10),(8,10),(8,15),(9,10),\\
&(10,10),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),\\
&(12,15),(14,15),(15,16).
\end{split}
\]
The whole-board runs reject all 19. This covers every board once the axes
are ordered; no budget stop is treated as a rejection. No lower-bound/minimum
question remains for this negative case. The run certificates here are
executable exhaustive tests with a separate mathematical completeness proof,
not yet a kernel computation of the large search tree. The Lean padding and
residual partition check are distinct from those external tests.
