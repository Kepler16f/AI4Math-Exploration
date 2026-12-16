# Exactly 25 deep edges reduces to a nine-cycle

Assume the certified exclusion of 41-point kissing codes in five
dimensions with at least 17 exact antipodal pairs. Define the strict
deep graph of a code by an edge for every inner product below −1/2.
Then the graph has at least 25 edges. If it has exactly 25 edges, it
is the disjoint union of sixteen K2 components and a C9. In this case
one can replace the sixteen K2s with exact antipodal pairs without
changing the residual nine-cycle.

Proof. Points in different deep components are mutually safe, i.e.
their absolute products are at most 1/2. Within any component, take an
independent set I and replace the whole component by both signs of each
point in I. This preserves all kissing inequalities: I is internally
safe, and cross-component safety is invariant under changing signs.
The operation supplies |I| exact pairs. In any bipartite component a
larger colour class yields at least as many replacement points as the
original component.

Let t be the number of tree components (including isolated vertices).
For a graph with n vertices and e edges,
$
t=n-e+\sum_{H\text{ not a tree}} (e(H)-v(H)),
$
where H ranges over connected components and every summand is
nonnegative. If e≤24 with n=41, then t≥17; replacing the tree
components and trimming to 41 points while retaining 17 pairs is
impossible. Thus e≥25.

If e=25, then t≥16; the same argument gives t=16 and all non-tree
components are unicyclic. A tree on three or more vertices has an
independent set of size at least two, so all tree components must
have size one or two. If there is an isolated vertex, converting the
trees gives a surplus of at least one point over the original count.
There is at least one non-tree component since the trees contain at
most 32 vertices. Deleting one vertex on the unique cycle of such a
component leaves a bipartite forest and supplies an independent set
of size at least half of the remaining vertices. Replacing this
component loses at most one point and creates at least one further
pair. This is again impossible. Therefore the trees are sixteen K2s.

The nine remaining vertices cannot contain a bipartite component,
since it could be converted without a loss and would supply another
pair. The strict deep graph is triangle-free, because the vector sum
of a strict deep triangle would have negative squared norm. Every
nonbipartite unicyclic component therefore has at least five vertices,
so only one component remains. If it has a leaf, delete that leaf's
sole deep neighbour and insert the leaf's antipode. This preserves
the total count and yields a seventeenth pair, again impossible.
Consequently the component is the cycle C9.

Conversely, 16 exact antipodal pairs and a C9 give exactly 25 deep
edges. Thus ruling out this specific C9 branch is equivalent to
improving the universal lower bound of 25 deep edges to 26. This
reduction itself does not rule out that branch.

## At most 26 edges

The same argument shows that a hypothetical 41-point code with at
most 26 strict deep edges can be converted either to one with 16
exact antipodal pairs, or to one with 15 exact antipodal pairs and
an eleven-cycle of residual deep edges. Here is the additional
case with exactly 26 edges. The sum k of the independence numbers
of all bipartite components is at least the number of tree
components, which is at least 15. Replacing the bipartite components
preserves at least 41 points. If k≥16, retain sixteen pairs, or
contradict the earlier theorem if k≥17.

If k=15, there are exactly fifteen tree components, each a K2 or
an isolated point. All remaining components are nonbipartite
unicyclic. An isolated point gives a one-point surplus when the
trees are replaced, enough to convert any remaining unicyclic
component and produce at least two more pairs. This is impossible.
Thus there are fifteen K2s and eleven other vertices. After
converting these K2s, a leaf of any remaining component can produce
a sixteenth pair by deleting its single deep neighbour and adding
its antipode. If there are no leaves, all remaining components are
odd cycles of length at least five. Their orders sum to eleven,
so there is just an eleven-cycle.
