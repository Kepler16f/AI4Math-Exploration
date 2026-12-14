# The unrestricted rank-31 value in Erdős problem 616 is six

Research note and reproduction notes, December 14, 2026. This settles the unrestricted rank-31 value, not the answer for every rank. The proof is computer-assisted only through the public reductions and certificates of Blake Stone. The closing argument is analytic. No claim of worldwide priority or end-to-end Lean certification is made. See the [validation report](Validation.md) for which parts are checked by Lean.

## Statement

Let F be a family of sets of size 31 such that every nonempty subfamily of at most seven members whose union has size at most 90 has a common point. Then a set of at most six points meets all members. There are examples requiring six points even for the original, stronger local condition that tests arbitrary subfamilies.

## Public inputs under a putative counterexample

Use Stone's [minimum-pair geometry](https://github.com/blakestone-x/math/blob/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-26/geometry.md), [rank-31 reductions](https://github.com/blakestone-x/math/tree/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-31) and [pivot and forced mixed quartet](https://github.com/blakestone-x/math/blob/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-31/forced-34.md) and the accompanying [exchange lemma](https://github.com/blakestone-x/math/blob/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-31/argument.md) and [projection lemma](https://github.com/blakestone-x/math/blob/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-31/projections.md). The consequences needed are exactly the following:
1. All pairs of distinct members intersect in at least seven points and some pair intersects in seven. For any triple of distinct members with common size u≤6 the sum of any two of its three pair intersection sizes is at most 13+u. The same lower bound of seven on pair size is trivially true when comparing a member with itself.
2. For any pair C,D meeting in seven points, through each of the seven points q of C∩D choose a companion E_q whose intersection with C∩D is just q. It meets C,D in seven points apiece. The parts of the chosen companions off C∪D are disjoint. On each of C∖D and D∖C, any two projected companion rows intersect in three or four points, and each used point occurs in at least three of the seven rows.
3. Somewhere there is a mixed pair: a pair A,B meeting in seven, with two companions C,D for distinct pivots, where |A∩C∩D|=3 and |B∩C∩D|=4 after exchanging A,B. Such C,D meet in seven: no common point in A∩B, none outside A∪B, and 3+4 in the two remaining parts.

Input 1 and the disjoint exterior fact are analytic. The pair type, pivot facts and forced mixed input use the public verification. No larger 223-vertex or synchronized matching result is needed.

## Closing proof

For any minimum pair C,D, choose its seven companions, and let W be the set of all points occurring in at least two of them. Their pivots are distinct, and their exteriors outside C∪D are disjoint. Thus W⊆C△D.

We claim every member R meets W in at least seven points. Suppose instead it meets W in at most six. Because F has no transversal of size at most six, choose a member G avoiding R∩W. Put m=|R∩G|, so 7≤m≤31. The seven sets R∩G∩E_q are pairwise disjoint since a point in two belongs to W. Each has size at least min(7,m−6): if its size u is at most six, small-triple gives m+|R∩E_q|≤13+u, so u≥m−6; otherwise u≥7. If some labels in the triple coincide, its common size is already the intersection size of the other pair and is at least seven, so this use of small-triple does not require any assumption on duplicate labels.

Consequently m≥7min(7,m−6). For 8≤m≤12 the right side is strictly larger than m, and for 13≤m≤31 it is 49. So m=7. The disjoint seven traces each have size one; they cover R∩G. Thus the same seven E_q constitute an R,G companion star. Pick any two of their R-side projections (six-sets in R∖G). Their union has size at least 8 because their intersection has size at most 4. Both projections are contained in W, since every used R-side point occurs in at least three of the same seven companion rows. Thus |R∩W|≥8, contradiction.

Apply the claim to the mixed C,D in input 3 and take R=B. By the companion sizes and the mixed overlap,
    |B∩W|≤|B∩(C△D)|=7+7−2·4=6,
contradicting the claim. Hence six points suffice.

## Sharpness

Use a 16-point core, with one member for each of its 11-subsets, adding 20 fresh points private to that member. Any family of at most three members shares a core point, since the three omitted five-sets cannot cover the core. Any four members already have at least 11 core points and exactly 80 distinct private points, exceeding 90. Thus no empty-intersection family has union of size at most 90. Any transversal may replace each private point by a core point in its unique member, so the least transversal size is exactly that of all 11-subsets of 16, namely six. This is the classical Erdős–Hajnal–Tuza construction with private padding.

## Reproduction

The source snapshot and hashes are pinned by the [replay script](../scripts/replay-stone.sh). Use Stone's original rank-31 folder, run the pivot C++ verifier against the event stream with assertions, and run fano.py and fan_audit.py comparing the two outputs with their reference files. We independently replayed these and matched the reference. The arguments in the public geometry, exchange and forced-34 notes are mathematical inputs, not consequences of comparing stdout alone. Our additional final proof requires no new enumeration.

The original rank-31 optimum is named `Rank31.t31_eq_six` in `Exact31.lean`. Its only external proof parameter is `StoneReduction`.
### Independent sharpness of the local budgets

For the edge budget, take all 31-subsets of a 37-point set, as in
Stone's general example. Any six meet but the transversal number is seven.
For the vertex budget, pad every 13-subset of a 19-point core with 18
private points. It too needs seven points to hit all edges. Up to three edges
meet; an empty-intersection quartet has at least 18 core points by counting
its 52 core incidences with multiplicity at most three, so it occupies at
least 90 points. Five or more edges exceed the budget as well. Explicit
witnesses attaining 7 edges and 90 points respectively are checked in
`Sharp.lean`. The examples are classical-style constructions, not claims
of separate priority.
