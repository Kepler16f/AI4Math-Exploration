# Three local exclusions and removal of pair size 14 at rank 36

Local finite-search argument; not a solution for arbitrary rank.

## Assumptions and elementary restrictions

The argument is under contradiction in an edge-minimal family of 36-sets
with transversal number at least eight. Use the previously established
minimum-pair geometry of Blake Stone (parameter x=7, delta=0), the repeated
set lemma (W), and the distinct-pair upper cap of 14. The local search
does not use any other computational inputs.

In particular all triples meet, and any pair of distinct edges has size
between 8 and 14 in intersection. For a minimum pair A,B (intersection 8)
one may choose a companion through any one prescribed point of their
intersection meeting this intersection only there. It meets each of A,B
in eight points, and companions at distinct pivots have disjoint parts
off their union. For every other edge R, W gives
|R intersect (A symmetric difference B)| >= 7. Thus a triangle with
sorted pair sizes p <= q <= s and common size u satisfies
q+s >= 7+2u if p=8. This also holds if R coincides with a member of
the minimum pair (the symmetric difference calculation gives 28).
When u<=7 the small-triple bound is q+s<=15+u. This implies
p+q+s <= floor(3(15+u)/2) <= 26+u. For repeated labels equality of
the two edges means pair overlap 36, which the checker expressly allows.
All other nontrivial repeated intersections also satisfy these rules.

Every empty-intersection quartet has at most 38 repetitions. No triple
in such a quartet has size greater than 7: for a triple of size u
the first three labels contribute at least 2u repetitions and the
last contributes at least 12, but this estimate alone is insufficient.
Instead order the vertices by taking the three pair intersections with
the remaining edge: their sum is at least 24, and each twice-counted
point in them contributes at least one repetition between the first
three edges outside their common intersection. Adding these to 2u and
the last edge's new repetitions gives the bound 2u+24<=38.
Conversely every triple of common size <=7 must occur in some
empty-intersection quartet by avoidance of all its common points.

## Finite computation

Run in the folder containing this note:

    g++ -std=c++17 -O3 local36.cpp -o local36
    ./local36 | diff -u local36.log -

This is a parameter adaptation of Blake Stone's rank-31 checker, source
URL pinned in the code. Unlike that calculation, no event file, exchange
hypothesis, or previously enumerated list is used. The code checks, in
order, the exclusion of companion types (6,7), (6,6), and (5,6), allowing
(7,7) throughout. All removals apply under every relabeling.

For auditing, a quartet is represented by the 15 membership masks,
with A,B,C,D indicated by bits 1,2,4,8. The function bases enumerates
joint intersections in decreasing mask order, fixing the fourfold
intersection to zero. Each triple-cell point contributes two repetitions;
a pair contributes just its exclusive cell size. Möbius inversion checks
that there are no negative cells. The live list contains every necessary
quartet type; the faces list contains all its small triangles. The
tight(a,b) function encodes C,D as distinct-pivot companions at A,B,
where their overlaps in A and B are a,b respectively.

At a fixed quartet select seven points, banning a whole triple-cell among
them. It is enough to test selected such requests. An avoiding fifth
edge must exist. Case::extensions enumerates all relevant traces by
entering its new cell counts in decreasing mask order. The branch that
hits every triple-cell is irrelevant precisely because a complete
triple-cell was banned. All empty-intersection projections and all
small triangles must occur in the current lists.

Upon choosing a proposed response, every old cell splits in two. A
request for seven points splits in every feasible way. Each such
refinement has to admit some response, necessarily by splitting one
of its earlier candidates. Within a cell of size u+v split into the
old-only and new portions, with ban counts s,t, a previous response
taking k points must take between max(0,k+s-u) and min(k,v-t) from
the new portion. For the outside cell, the old-only capacity is
unrestricted. The final split also enforces minimum intersection 8
and the small-triangle excess bound. Node::possible checks the newly
formed triangular and empty-quartet projections. Previously present
projections were already checked. Requests missing any known edge may
be ignored; this never creates a contradiction.

One request for which all responses are refuted suffices. Dropping
entire oversized requests, returning inconclusive at the node or depth
budget, or checking only a few requests can only weaken the result.
A possible split at the terminal level makes that request inconclusive,
never refuted. The byte cells are sufficient: at most eight assigned
labels and one proposed response are in use, and even a union from a
tight quartet with five new edges has size at most 106+5*28=246.
The output gives 4, 14, 583 visited search nodes respectively. These
are counts of recursive calls, not counts of all tested assignments.

## Consequence: distinct pair size 14 is impossible

Suppose |C intersect D|=14, and write T=C intersect D. For each seven-set
J in T, avoid T minus J. The trace lemma yields an edge F_J with trace J
on T, meeting each of C,D in eight points, so that
C intersect F_J = J union {i_J}, D intersect F_J = J union {j_J},
where i_J belongs to C minus D and j_J belongs to D minus C.
Complementary J and J* = T minus J have equal exterior labels: this
follows separately on each side from triple intersection. Every other
edge with the same trace likewise meets C,D in eight, and comparing it
with F_{J*} gives the same exterior labels. Sharing its eight-point
C-trace with F_J would by W give overlap at least 15, impossible for
distinct edges. Thus F_J is unique.

Take neighboring J,L with |J intersect L|=6. If i_J and i_L differ, at
the minimum pair C,F_{J*}, the edges F_J and F_L are companions at
distinct singleton pivots i_J and the point of L minus J. Their C-side
overlap is exactly 6. For overlaps (a,b) of any two opposite companions,
W applied with one companion as donor at a minimum pair involving the
other shows 8+b-a>=7 and 8+a-b>=7, hence |a-b|<=1.
All possible types (6,5), (6,6), (6,7) have just been excluded.
Thus i_J=i_L. The Johnson graph is connected by single exchanges,
so i_J is constant.

Now fix J and w in J. Choose X meeting C intersect F_J only at w.
Then |CX|=8, and X avoids the constant exterior label i. The trace
size u=|CDX| is at least seven by the small-triangle inequality, and
at most eight. If u=7 the trace lemma, or directly the small-triangle
inequality, gives |DX|=8. Uniqueness then forces X=F_{CDX}, impossible
because i is absent. Thus u=8, and CX consists exactly of the seven
points of T minus J and w.

It follows that every eight-set in V_C = T union {i} occurs as a
minimum trace on C. For traces containing i this is supplied by F_J,
and for any eight-set U inside T choose w in U and apply the last
paragraph with J=(T minus U) union {w}. Every minimum trace on C
meets all these eight-sets, so must itself be contained in the 15-set
V_C. For an arbitrary distinct edge G, the overlap size h=|CG| is
between 8 and 14, and every (h-7)-subset of CG occurs as a trace
on CG of an edge minimum to C and G. Thus CG is contained in V_C.
The same statement applies to every edge with a 14-neighbor.
In particular V_D=T union {j}, with j the common j_J by symmetry.

For any six-set S inside T use the edge X whose trace on C is
U=T minus S. The eight edges F_{S union {w}} for w in U are
companions at C,X with distinct pivots w and identical seven-point
projections S union {i} on C. The exclusion of (6,7) and the
imbalance bound imply that these eight edges have all pair overlaps
14. Thus whenever |J intersect L|=6, the two edges F_J,F_L meet
in 14 points. By the conclusion about all edges with a 14-neighbor,
F_J has a 15-set V_{F_J} supporting every pair intersection with
another edge and realizing every eight-set inside it as a minimum
trace. This 15-set contains J union {i,j} by the intersections with
C and D. Its remaining six points Z_J lie outside C union D.
For neighboring J and L the intersection of their two 15-sets
has size at least 14 and consists of six points in T, two exterior
labels and the common points of Z_J and Z_L. Consequently Z_J=Z_L.
Connectivity makes this set Z independent of J.

Let P=Z union {i,j} and Omega=P union T, of sizes 8 and 22.
An arbitrary edge G meets T in at least seven points, since CG
is supported on T union {i} (and C itself contains T). Write
t=|G intersect T| and p=|G intersect P|. For every seven-set J
in T the edge G meets P union J in at least eight points, by
intersection with F_J (also true if G=F_J). Choosing J with
|J intersect G|=t-7 gives p+t>=15.

Every 15-subset H of Omega is now realized exactly on Omega.
Indeed H contains some seven points of T, written as T minus J.
Its remaining eight points form a minimum trace on P union J,
so choose a realizing edge G at F_J. Since G has at least 15
points on Omega, it must contain all seven points of T minus J.
Therefore G intersect Omega = H.

Finally take a 20-subset of Omega containing T union {i} and
partition it into four disjoint five-sets, one of them the
complement of T union {i} in that 20-set. Realize the four
15-set complements, taking C itself for T union {i}; this is
valid since j and Z lie outside C. No point outside Omega can
be common to these four edges since C intersects every other
edge only in T union {i}. Their intersection is therefore empty,
and their union has size at most 20+4*21=104, a contradiction.
This proves the distinct-pair cap of 13 and rules out type (7,7).

### Alternate Johnson proof using only the (6,7) exclusion

If neighbors J,L have i_J different from i_L but j_J=j_L, the same
companions F_J,F_L at C,F_{J*} meet D together in seven points, so
W at D,F_J with donor F_L gives |F_J intersect F_L|>=13. Their C-side
overlap is six, forcing type (6,7). Thus unequal i labels force unequal
j labels. For fixed J consider the 49 neighbors L, indexed by the point
added and the point deleted. Among those with i_L different from i_J,
all j_L are distinct: for different additions, the edges F_L are
companions with different pivots at C,F_{J*}, and their points j_L
are outside this pair because j_L differs from j_J. For different
deletions use the complementary edges F_{L*} at C,F_J instead.
Consequently at most 22 neighbors change the i label. Some neighbor
therefore keeps it. In any triangle, if two i labels agree their j
labels also agree by symmetry; if the third i label differed, the
injectivity just proved at the third vertex would fail. The 7 by 7
neighbor grid has every row and column forming a clique with J, so
one equal neighbor propagates through its row and then each column.
All i labels are constant as before.
