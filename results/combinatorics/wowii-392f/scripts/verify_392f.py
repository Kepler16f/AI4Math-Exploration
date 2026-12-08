"""Check the #392f counterexample family G_k, k >= 3. Standard library only."""
from itertools import combinations
import sys

A, B, L1, L2, R1, R2, X, H, Y = range(9)
BLOCK = (
    (B, L1), (B, L2), (A, R1), (A, R2),
    (L1, R1), (L1, R2), (L2, R1), (L2, R2),
    (A, X), (X, H), (H, Y), (Y, B),
)
MATCH = ((A, X), (H, Y), (B, L1), (L2, R1))
CHOSEN = {A, B, L1, L2, H}

def adjacency(n, edges):
    graph = [set() for _ in range(n)]
    for v, w in edges:
        assert v != w and w not in graph[v]
        graph[v].add(w)
        graph[w].add(v)
    return graph

def dominates(graph, s, waived=frozenset()):
    return all(v in s or v in waived or len(neighbors & s) >= 2
               for v, neighbors in enumerate(graph))

def verify(k):
    assert k >= 3
    g = adjacency(9, BLOCK)
    assert dominates(g, CHOSEN, {H})
    assert not any(dominates(g, set(d), {H})
                   for t in range(5) for d in combinations(range(9), t))
    assert len({v for edge in MATCH for v in edge}) == 8
    assert all(w in g[v] for v, w in MATCH)
    n = 9*k + 4
    s, t, p, q = range(n-4, n)
    offsets = list(range(0, 9*k, 9))
    edges = [(s, p), (t, q)]
    edges += [(j+v, j+w) for j in offsets for v, w in BLOCK]
    edges += [(i, j+H) for i in (s,t) for j in offsets]
    graph = adjacency(n, edges)
    visited, frontier = {s}, [s]
    while frontier:
        for v in graph[frontier.pop()] - visited:
            visited.add(v)
            frontier.append(v)
    assert len(visited) == n
    minimum = min(map(len, graph))
    min_vertices = {v for v, adj in enumerate(graph) if len(adj) == minimum}
    assert minimum == 1 and min_vertices == {p,q}
    supports = set.union(*(graph[v] for v in min_vertices))
    special = {v for v, adj in enumerate(graph) if len(adj & supports) == 1}
    assert special == {p,q}
    two = {v for v, adj in enumerate(graph) if len(adj) == 2}
    assert two == {j+v for j in offsets for v in (X,Y)}
    low_neighbors = set.union(*(graph[v] for v in two))
    assert not any(graph[v] & low_neighbors for v in low_neighbors)
    # Delete the 2 hubs: only the blocks are nontrivial, with matching
    # number <= floor(9/2) each. At most 2 edges of a matching hit the hubs.
    assert all(v in {s,t} or w in {s,t} or v//9 == w//9 for v,w in edges)
    matching = [(s,p), (t,q)] + [(j+v,j+w) for j in offsets for v,w in MATCH]
    assert len({v for edge in matching for v in edge}) == 2*len(matching)
    assert all(w in graph[v] for v,w in matching)
    # Only H has neighbours outside each block, so the local lower
    # bound applies to every global 2-dominating set, and p,q are forced.
    for j in offsets:
        assert all(graph[j+v] <= set(range(j, j+9)) for v in range(9) if v!=H)
    dom = {p,q} | {j+v for j in offsets for v in CHOSEN}
    assert dominates(graph, dom)
    lhs, rhs = len(dom), len(matching) + len(special)
    assert lhs == 5*k+2 and rhs == 4*k+4 and lhs > rhs
    print(f"k={k}; n={n}; gamma2={lhs}; matching={len(matching)}; "
          f"restricted_matching=0; |U|={len(special)}; RHS={rhs}; gap={lhs-rhs}")

if __name__ == "__main__":
    for k in (list(map(int, sys.argv[1:])) or [3,4,5]):
        verify(k)
