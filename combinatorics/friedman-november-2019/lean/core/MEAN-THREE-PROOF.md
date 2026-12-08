# A universal width bound at mean at most three

**Theorem.** Let \(P\) be an edge-connected grid polyomino of area \(a\),
and let \(D\) be the larger side of its bounding box. In a \(w\times h\)
rectangular tiling by its grid-congruent copies, let \(N\) count tiles
and \(E\) count **distinct unordered pairs** sharing a cell side. Put
\[
 M=\left\lfloor\frac{4D^2}{a}\right\rfloor-2,\qquad
 \gamma=3+\frac{1}{1+2M}.
\]
Then
\[
 E\ge\frac{\gamma}{2}N-
 \left(\frac34+\frac{1}{4(1+2M)}\right)(w+h)
 \ge \frac{\gamma}{2}N-(w+h).
\]
If the degrees are exactly the elements of a nonempty finite set
\(S\), each occurring equally often, and
\(\mu=|S|^{-1}\sum_{s\in S}s<\gamma\), then
\[
 \min(w,h)\le\left\lfloor\frac{4a}{\gamma-\mu}\right\rfloor.
\]
Existence and a minimum-area rectangle are effectively decidable. In
particular this holds for every \(P\) and every \(S\) of mean \(\mu\le3\).

**Proof.** Write \(T=w+h\). After a tile \(R\) is deleted, every
remaining component of the tile-contact graph contains a tile
meeting the wall. Otherwise its cell union \(C\) is side-step closed
except into \(R\): it cannot step outside the rectangle because it
does not meet its wall, and a step into a different surviving tile
would stay in the same contact component. Any cell of \(C\) at or
beyond a coordinate extreme of \(R\) could be followed outward along
a grid ray forever without hitting \(R\), contradicting boundedness
of \(C\). Hence \(C\) fits strictly inside both bounding intervals of
\(R\). It cannot contain a tile congruent to \(R\), since the sum of
the two coordinate spans is unchanged even under an axis swap.

Draw the rectangular grid on cell centers and contract a spanning
tree within each tile. The remaining unit-contact arcs may be
parallel. The bounded face walks still have length at most four,
and the exterior walk has length at most \(2T-4\). Any internal loop
lifts to an unused internal edge plus the unique tree path joining
its ends, a grid Jordan curve in one tile. Any different tile
strictly enclosed by that curve would contradict the preliminary
fact. Indeed, grid paths avoiding the enclosing tile cannot cross
its lifted curve. Contraction/lifting preserves the side of each
other tile, by taking disjoint small regular neighborhoods of the
tile trees. Delete innermost empty monogons successively; no
face-walk length increases. We obtain a loopless plane multigraph
with the same distinct adjacencies, and all wall tiles still
incident to the outer face.

A **digon** is the bounded disk between two specified parallel arcs
\(uv\). Write \(m\) for its strict-interior vertex count and \(e\) for
the number of distinct pairs represented by arcs in its closed disk,
excluding the endpoint pair \(uv\). We claim
\[
 e\ge\tfrac32m. \tag{1}
\]
The disk has this exit property: after any one of its vertices is
deleted, each surviving interior vertex can reach a surviving one of
\(u,v\) by a path in the disk. To see this, use the preliminary fact
to choose a path avoiding the deleted vertex and ending at a wall
tile, then truncate at the first boundary endpoint. No edge can
cross the boundary away from an endpoint.

Induct on the disk's arc count. With no proper child digon, the
two boundary arcs are its only parallel arcs, so Euler gives
\(e-m+1\) interior faces. Their total walk length, \(2e+2\), is at
most \(4(e-m+1)\), giving \(e\ge2m-1\). This implies (1) for \(m\ge2\),
and \(m=0\) is immediate. If \(m=1\), deletion of each endpoint in turn
forces adjacency to the other, giving \(e=2\). Otherwise choose a
proper child digon. It inherits the exit property, by truncation at
its own endpoints. Collapse the child by deleting its strict interior
and keeping one boundary arc; retain a parent boundary arc if it
shares one. The face on the other side of the deleted arc has a
one-edge replacement and does not grow. The remaining disk has the
exit property by projecting any passage through the child to its
retained arc, or skipping a passage that returns to the same endpoint.
Both smaller disks have fewer arcs. Their interior-vertex counts
add. Their distinct-pair counts also add: any pair touching a strict
child interior vertex occurs only in the child, and the only pair
occurring on both sides is the child endpoint pair, excluded from
the child count and represented in the quotient unless it is the
parent endpoint pair. This proves (1).

For each pair supporting parallel arcs, use the two arcs bounding
the unbounded face of the subgraph consisting of that pair's arcs.
They enclose one **profile disk** containing all other arcs of that
pair. Distinct pairs' profile boundaries share no arc and at most
one endpoint. By Jordan separation their open interiors are
disjoint or nested. Choose the inclusion-maximal profile disks and
collapse them, retaining one arc per pair. Their strict interiors
are disjoint, and all maximal endpoints survive. A nonmaximal
profile of a different pair has at least one endpoint strictly
inside its enclosing profile (the two boundaries share at most one
endpoint), so its parallel family cannot survive. Thus the core is
connected and simple. Writing \(N_0,E_0\) for its vertex and edge
counts, Euler and the surviving face-walk bounds give
\[
 2E_0\le (2T-4)+4(E_0-N_0+1),\qquad E_0\ge2N_0-T. \tag{2}
\]
Bridges are counted twice in the appropriate facial walk.

A maximal profile boundary lifts to its two unit contacts and the
two paths joining their ends in the endpoint tile trees. Inside
tiles lie on the bounded side of the lifted Jordan curve, hence
in the combined bounding box of the two endpoint tiles. Each side
of this box is at most \(2D\), since the endpoint tiles touch.
Counting also both endpoint tiles bounds every strict interior by
\(M\) disjoint copies. Assigning each maximal profile to its
distinct retained edge gives
\[
 N-N_0\le ME_0. \tag{3}
\]
Every contact lost from the core touches an interior vertex of a
unique maximal profile and belongs only to its closed disk; the
endpoint pair is not counted in (1). In the opposite direction
every counted profile contact touches an interior vertex, since
there are just the two boundary vertices. Thus
\[
 E\ge E_0+\tfrac32(N-N_0). \tag{4}
\]
From (2)–(3), \((1+2M)E_0\ge2N-T\). Substituting (2) into (4)
and then using this last bound gives
\[
 E\ge\tfrac32N+\tfrac14E_0-\tfrac34T
 \ge\tfrac{\gamma}{2}N-
 \left(\tfrac34+\tfrac1{4(1+2M)}\right)T.
\]
The boundary coefficient is at most one. Balance and area give
\(2E=\mu N\) and \(aN=wh\); hence
\((\gamma-\mu)wh\le2a(w+h)\). With \(w\le h\), use \(w+h\le2h\)
and \(h>0\) to obtain the claimed width cutoff.

For each remaining width, run a finite-state frontier by columns.
A state retains live tile placements, their side halos, canonical
identifiers of the bounded number of live tiles, the already-seen
contacts between live pairs, and the accumulated contact counts.
An owner retires only after no later side can meet it; at that
point record its final degree. Each transition records the
increment in length and the newly retired degree counts, and
start/end states require no tile overhang. This is finite because
\(P\) and the width are fixed, and degree is bounded by the tile
perimeter.

The resulting vector set is effectively semilinear. By state
elimination, take the regular expression for the accepting
paths; on count vectors, union remains union and concatenation
becomes set addition. For the star of
\(\bigcup_j(b_j+\mathbb N P_j)\), choose the subset \(J\) of pieces
used at least once. Its contribution has base
\(\sum_{j\in J}b_j\) and periods \(b_j\) and all elements of \(P_j\)
for \(j\in J\); the empty subset contributes zero. Balance,
positivity, absence of other degrees, and length bounds are
Presburger conditions. Decide existence at each width, find its
minimum length when it exists, and compare areas. \(\square\)

## Formal scope

Lean checks grid-isometry span invariance and contact reachability
after one tile is deleted; the scalar conclusions of Euler face
counts and recursive digon certificates; finite maximal-profile
selection from explicit laminarity hypotheses; precise distinct-pair
and finite-cell cardinal accounting; and the final rational and
natural width estimate. Constructing the plane-map certificate
from a tiling, the lifted Jordan geometry and local split
certificates, and the strip-automaton/Presburger argument remain
handwritten. See README.md for exact names and replay.
