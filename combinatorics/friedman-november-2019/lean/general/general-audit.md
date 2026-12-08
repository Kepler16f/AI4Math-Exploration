
# General-results proof and replay audit

This dossier accompanies the general-results section. The model allows every
rotation/reflection of a single edge-connected grid polyomino. Contacts are
between distinct tiles sharing at least one cell side, and balance means the
requested degree set is exact and each class has the same positive size.

## Scope and checks

- **Universal repertoire.** Finite contact planarity follows by contracting
  a connected set for each tile, deleting loops and merging parallel edges.
  Passing to the induced graph after removing all degree-1 and degree-2
  vertices does not increase its edge count beyond the planar bound; each
  lost edge is incident to at least one removed vertex. If fewer than three vertices
  remain, retain this exception before using \(3N-6\). The full-side leaf
  proof covers either missing axis and checks degenerate one-cell-wide boards
  separately. The extremal calculation gives at most eight degrees and
  maximum degree thirteen; it makes no attainment claim. For a signature with
  a leaf, multiplicity must be two, maximum degree nine, and area at most
  sixteen times the prototile area.
- **Rectangles.** A possible neighbor of the bottom-right portion of a corner
  tile cannot start above the bottom wall, and every copy's height is at least
  the short prototile side. The corner argument also covers a missing inward
  side when a board is narrow. When two consecutive short-width upright tiles
  appear along the long inward side, they have the same height and meet along
  their complete sides. A copy above the first starts at the outer wall and
  covers its entire short top. In the edge budget, touching a board side by a
  rectangular tile necessarily presents its complete coplanar side.
- **One-axis convexity.** D4 may swap the convex direction, which is why both
  swapped neighbors are a separate case. Connected row-convex intervals in
  consecutive rows of a single tile overlap. The two neighbors cannot reverse
  their order without intersecting. Only central gaps containing a cell
  adjacent along a horizontal side are needed; every nonempty finite gap
  between occupied extrema has such a cell. The bound concerns S containing
  2, not all signatures of column-convex P.
- **Width algorithm.** A bounded window need only recover each tile's
  placement and all placements on its side halo; repeated contacts are
  deduplicated. Sentinel labels prevent a partial placement at a boundary.
  Effective ultimate periodicity is only for a fixed width. No unbounded
  minimization or negative decision is deduced without a width cap.
- **Stationary LP.** Consistency of opposite overlap marginals propagates
  to translates of every smaller pattern inside an L-window. Diagonal
  compactness is needed; arbitrary chosen LP solutions need not be consistent
  across L. For a finite board one uses only full windows, so all local tests
  with support there see valid plane-style configurations; boundary anchors
  are deliberately omitted and paid for in the residual. Dividing by the
  whole-board area gives intensity 1/(A|S|), not 1/|S|. The LP is not claimed
  sufficient for a finite rectangle.
- **Dilation.** In a complete cover by scaled copies, the row-major first
  unfilled cell is the corner of an absolute k-grid block, even when it lies
  in an incomplete far-side block. The aligned actual tile covering it would
  then fail to fit if it used the incomplete block. This prohibits incomplete
  blocks at the end and gives the exact inverse preserving contact graphs.

## Equal ordinary spectra, different balanced spectra

Primary reference: Andris Cibulis and Andy Liu, *Packing Rectangles with
the L and P Pentominoes*, Math Horizons 9(2), 30–31 (2001),
[DOI](https://doi.org/10.1080/10724117.2001.12021862).
The [author-posted text](https://www.researchgate.net/publication/326006254_Packing_Rectangles_with_the_L_and_P_Pentominoes)
explicitly gives the same exclusion list for the two shapes, and
Reid's complete prime lists corroborate it ([L](https://sicherman.net/mikereid/l5_rect.html),
[P](https://sicherman.net/mikereid/p5_rect.html)).
Use this primary theorem, not the shared ordinary minimum alone.

Run, with Python 3 and a C++17 compiler:

    cd spectrum
    python3 verify_spectrum_counterexample.py

The P witness is checked by building cell ownership and counting
distinct neighboring owners. For the L negative, every tile intersecting
the k-window may extend at most three cells past it; its halo extends at
most one further; a tile meeting that halo may extend another three.
Thus a virtual board padded by seven in every artificial direction gives
the same relevant neighborhoods as any sufficiently large real board.
A false depth-12 corner excludes boards with both sides at least 19.
For each of the remaining short sides a false full-width prefix likewise
bounds the other side below the listed padding horizon. The replay
checks exactly all residual dimension pairs matching divisibility by
10 and tile count greater than five, both necessary for S={3,5}.
Handshaking adds no constraint here since the degree sum is eight.

The C++ search covers its tested cells by branching on all placements
covering a chosen uncovered cell. Previously observed distinct adjacent
owners provide the current lower bound on each candidate's degree;
each additional owner consumes one to five outstanding halo cells.
The optional subset-of-halo dynamic program is a relaxation: it
retains masks of placements individually disjoint from the built
partial tiling but makes no consistency assumption for cells of those
placements off the halo. A genuine completion yields a disjoint
partition into such masks, so the pruning is sound. Completing a
virtual tested window without proving a full tiling counts as success
and therefore cannot cause a false negative. A search cap returns a
distinct nonzero status, not an exhausted negative. The residual full
search enforces exact balanced cardinalities. This replay is ordinary
exact software, not a Lean proof of the universal L5 exclusion.

## Lean boundary-counting formalization

See BoundaryCounting.lean and its axiom log. Cell owners define an actual
finite disjoint partition; degrees are cardinalities of distinct owners
across side-adjacent cells. Oriented boundary unit edges are represented
by two labeled horizontal sides and two labeled vertical sides, even on
degenerate rectangles, and mapped to the correct incident cell. From
equal true tile sizes and the exact balanced histogram the kernel proves
the area identity; summing disjoint exterior edge fibers proves the
boundary budget and width cutoff. The geometric implication providing
the hypothesis that each specified degree consumes at least b boundary
unit edges remains a mathematical proof, not a Lean theorem of this
module. The general LP compactness theorem, leaf topology, contact
planarity and axis-convex exclusion likewise are not claimed to be
mechanized here.


## Rectangular tile geometry

RectangularInterior.lean works in the same finite cell model. Each tile's
cells are precisely the integer points in its given coordinate box.
For an interior rectangle, the file explicitly constructs its four
distinct owner witnesses just beyond its four sides and proves that if
two witnesses belonged to one other rectangular tile, that tile would
also contain the central rectangle's lower-left cell. This verifies the
geometric lower bound of four distinct side-neighbors, without requiring
that the rectangles be congruent. The complementary corner theorem
guaranteeing some tile of degree at most three is a mathematical proof
in the article, not a theorem claimed by this Lean module.

To replay with Lean 4.19.0 and compatible Mathlib 4.19.0, make the
Mathlib packages visible on LEAN_PATH (for example use a shell in an
appropriately configured Lake project) and from this directory run:

    export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
    lean -o BoundaryCounting.olean BoundaryCounting.lean
    lean RectangularInterior.lean

Both logs report only the standard axioms propext, Classical.choice,
and Quot.sound. Neither module uses axioms of its own, sorry, or the
native reducer.

