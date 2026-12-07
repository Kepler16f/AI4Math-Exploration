# Independent t7-107 audit: three fixed rival types are necessary and sufficient

A **candidate** here is a connected 19-cell frame which admits two disjoint
t7-107 copies and three disjoint copies of each of its two free connected
one-cell deletions. A rival type blocks a candidate only if its exact
packing number is two and it is not congruent to t7-107.

## Sufficiency of the three fixed types

Coordinates are displayed by ordered pairs, with all orientations and
integer translations allowed.

* Bent six-cell Y: `(0,0) (0,1) (1,1) (1,2) (2,1) (3,1)`
* Straight five: `(0,0) (0,1) (0,2) (0,3) (0,4)`
* Skew four: `(0,0) (0,1) (1,1) (1,2)`

The exhaustive solver produces 77 candidates modulo free congruence.
The independent Python checker `geo_independent.py` enumerates connected
subsets directly inside each candidate. It verifies the target and
donor packing numbers 2, 3, and 3 and the first exact-two rival counts
62, 13, and 2 with the above test order.

The general completeness argument for candidate enumeration and the
native Lean replay are not part of this independent checker. See the
separate Lean area-19 proof for the universal conclusion.

## Necessity of at least three fixed types

The standalone script `geo_minimum_rivals.py` requires no input, catalogue,
or installed dependencies. Its three literal frames are connected, have
area 19, and have the required target and donor packing numbers. For
each one it grows all edge-connected subsets from singleton cells and
records every class of area at most 9 by exact D4-and-translation
canonical coordinates. Larger types cannot pack twice by area. Testing
disjoint pairs and triples then yields all exact-two rival classes
(excluding t7-107 itself). The three sets have cardinalities 1, 2, and
24 and are pairwise disjoint. Any fixed rival family covering these
three frames therefore has at least three members.

## Projection test for reverse checks

Let U be three disjoint copies of the imbalanced deletion and let x
be the only cell in F minus U. Suppose also that the balanced deletion
packs three times. Let δ be checkerboard defect. The balanced packing
forces δ(F) in {−1,1}; three imbalanced copies force δ(U) in
{−6,−2,2,6}; hence δ(U)=2δ(F) and the color of x is −δ(F).

On each diagonal coordinate (x+y or x−y) modulo 4, one imbalanced
donor contributes bin sizes (1,2,1,2) or (2,1,2,1), with the 1 bins in
the parity of its central cell. This is because the center and
the length-two arm's tip hit the two same-parity residues once each,
and the four neighbors hit each opposite-parity residue twice.

The three centers have color sum −δ(F), equal to the vacancy's color.
Their union U consequently has bin sizes 4 in the vacancy's parity and
5 in the other parity. Inserting x makes the histogram 4 precisely at
its residue plus two, and 5 on the three remaining residues. Thus all
possible vacancies of such triples lie in one coset defined by both
diagonal residues modulo 4. This can accelerate a reverse completion
test. It does not strengthen the cheaper absolute-defect filter on
frames already generated from a triple of imbalanced donors.
