# Erdős #616, general rank 36: a computer-assisted proof

Supporting proof note, December 14, 2026. This concerns unrestricted
36-uniform families, not every rank or a special geometric class.
No claim is made here about publication priority or Lean formalization.

## The claim and lower bound

Every 36-uniform family in which every nonempty subfamily with union size
at most 105 meets in a point has a transversal of size at most seven. In
fact, the upper proof only uses the local condition on at most seven
members. The lower construction satisfies the original full local condition.

For the lower bound use all 13-subsets of a 19-point core, appending 23
new private points to each subset. Up to three edges meet since their
core complements have size six. At least four distinct edges already
span at least 4·23+14=106 vertices (two distinct core blocks give 14).
A transversal can shift a private hit to a point of its corresponding
core block without increasing size. The transversal number of all
13-subsets of 19 points is exactly seven, by taking complements.

## Foundational geometry and distinct-pair reduction

Take an edge-minimal finite putative counterexample; finite avoidance
compactness allows this even for infinite ground sets or families.
In detail, a failure of a size-k transversal is witnessed by a finite
subfamily: take one edge A, and for each x in A apply induction to the
family of edges missing x at budget k−1, keeping those finite witnesses
and A (at budget zero, keep one edge). Distinct finite edges give a
set family; repeated labels are allowed in the local reasoning and
represent equality, not additional members of a subfamily.

Apply [Stone's analytic minimum-pair geometry](https://github.com/blakestone-x/math/blob/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-26/geometry.md)
with x=7, δ=0. All triples meet; all pairs have overlap at least eight
and at least one pair is minimum, of overlap eight. At a minimum pair
X,Y choose one companion at each of the eight pivots in X∩Y: it meets
X∩Y exactly in that singleton, meets each anchor in eight, and the
companions have disjoint parts outside X∪Y. If a triple overlap is
u≤7, the sum of any two of its pair overlaps is at most 15+u.
If a pair A,B has overlap 7+t for 1≤t≤7, any desired t-subset of A∩B
is the trace of a member meeting both in eight.

Progress.md proves the repeated-point bound |R∩W|≥7, where W is the set
of points repeated in the companions of any minimum pair. In particular
W⊆X△Y and |R∩(X△Y)|≥7. The same note proves that distinct pairs in an
edge-critical counterexample meet in at most 14; both steps are analytic.
In a minimum star two companions meet on the two shores with respective
overlaps (a,b). The spread bound applied at an anchor and one companion,
with the other as donor, gives |a−b|≤1.

The earlier checker ../scripts/local36.cpp excludes (6,7),(6,6),(5,6).
It was independently replayed and its output byte-compared. Its
logical scope and the code's exact integer trace search are described
in Local-proof.md. The analytic continuation PairCap.md then
excludes distinct-pair intersections 14, 13 and 12. Thus the only
companion types, up to shore exchange, are (4,4),(4,5),(5,5), and the
maximum distinct-pair overlap is 11.

## The additional exact search

For a minimum pair X,Y suppose an edge R has |R∩(X△Y)|=7. For
**any** star E_i at X,Y its repeated set W has R∩W=R∩(X△Y).
If G avoids those seven points, the eight R,G,E_i traces are disjoint
and each has at least min(8,|RG|−7) points. Since |RG|≤36, this gives
|RG|=8 and eight distinct singleton traces. Thus the same companions
recenter at R,G; each meets R and G in eight. A prescribed singleton
companion at X,Y can be included by choosing the other seven independently.
Two independent prescribed singleton companions at distinct pivots
can likewise be included together. This yields the following valid
conditions:
1. Every singleton companion E at X,Y satisfies |R∩E|=8.
2. Every G avoiding R∩(X△Y) satisfies |R∩G|=8.
3. Any two distinct-pivot companions of X,Y overlap in R in 4 or 5
   points and in 4 or 5 further points off R, by recentering.
4. With such a G and a singleton companion E, |G∩E|=8 and
   |R∩G∩E|=1.

The new `satfour` and `satfive` checks in locallast.cpp test exactly
these necessary conditions using mask intersections. The underlying
branch completeness is as in the earlier checker: each concrete
choice of a seven-point ban needs a witness; cell splits enumerate
all its possible incidence traces, and any one ban with all its
responses impossible refutes the node. Requests with oversized lists,
depth, or call count are discarded as inconclusive, not contradictions.
The search does not bound the total ground set.

An independently built sequential run starts at verified cap 11,
deletes the already excluded (5,6), then verifies and deletes (4,5),
then verifies (5,5). With cap 11 all other old nonminimum types are
already too large or violate the imbalance bound. The sequential
driver treats inconclusive as failure.

## Contradiction and exact value

With only (4,4) left, take any eight companions of a minimum pair.
Every pair of companions is minimum. Hence each of their 56 triples
has size at most four, by applying the symmetric-difference bound
to a minimum pair in the triple. Let d range over the positive
column degrees of both projected shores. Then the incidence sum
is 112, and the sum of d(d−1) is 448, since the 28 pairs each have
overlap eight and pivots/exteriors occur in at most one row.
The incidence-weighted average degree is 5. The exact identity

    6 Σ C(d,3) = 1344 + Σ d(d−5)²

makes the triple count at least 224. The triple cap gives 224 in
the other direction. Consequently every positive d is 5, contrary
to the incidence total 112 not being divisible by 5. No counterexample
exists; with the lower construction this gives t(36)=7.

A separate analytic lemma in Cap10-analytic.md narrows the pair cap to
10 but is not needed by this proof. No claim about other ranks follows.
