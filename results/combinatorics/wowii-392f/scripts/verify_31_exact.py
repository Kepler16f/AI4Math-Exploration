from functools import lru_cache
from itertools import combinations, product

BLOCK = [(1, 2), (1, 3), (0, 4), (0, 5), (2, 4), (2, 5),
         (3, 4), (3, 5), (0, 6), (6, 7), (7, 8), (8, 1)]
K = 3
SUPPORTS = (9 * K, 9 * K + 1)
LEAVES = {9 * K + 2, 9 * K + 3}
BLOCKS = [set(range(9 * i, 9 * i + 9)) for i in range(K)]
HUBS = [9 * i + 7 for i in range(K)]
G = {v: set() for v in range(9 * K + 4)}

def add(u, v):
    G[u].add(v)
    G[v].add(u)

for i, hub in enumerate(HUBS):
    for a, b in BLOCK:
        add(9 * i + a, 9 * i + b)
    for x in SUPPORTS:
        add(hub, x)
for x, y in zip(SUPPORTS, sorted(LEAVES)):
    add(x, y)
d = min(map(len, G.values()))
A = {v for v in G if len(G[v]) == d}
A2 = {v for v in G if len(G[v]) == 2}
NA = set().union(*(G[v] for v in A))
NA2 = set().union(*(G[v] for v in A2))
U = {v for v in G if len(G[v] & NA) == 1}

@lru_cache(None)
def nu(H):
    if not H:
        return 0
    v = min(H)
    R = H - {v}
    return max([nu(R)] + [1 + nu(R - {w}) for w in G[v] & R])

def whole_nu():
    # Enumerate the matching edges incident to the two supports; after
    # removing their endpoints, match each independent block separately.
    ans = 0
    for x, y in product((None, *G[SUPPORTS[0]]), (None, *G[SUPPORTS[1]])):
        if x is not None and x == y:
            continue
        used = {v for v in (x, y) if v is not None}
        ans = max(ans, len(used) + sum(nu(frozenset(B - used)) for B in BLOCKS))
    return ans

def subsets(vertices):
    for size in range(len(vertices) + 1):
        for chosen in combinations(sorted(vertices), size):
            yield set(chosen)

def gamma2():
    # Degree-one vertices must be selected. Edges between a block and
    # the support separator all go through the block's hub.
    gamma = len(G)
    for selected_supports in subsets(SUPPORTS):
        tables = []
        for vertices, hub in zip(BLOCKS, HUBS):
            best = {False: len(G), True: len(G)}
            for S in subsets(vertices):
                selected = S | selected_supports | LEAVES
                if all(v in selected or len(G[v] & selected) >= 2
                       for v in vertices):
                    state = hub in S
                    best[state] = min(best[state], len(S))
            tables.append(best)
        for states in product((False, True), repeat=K):
            # Every omitted support has its own selected leaf; one
            # selected hub is necessary and sufficient as a second neighbor.
            if len(selected_supports) < len(SUPPORTS) and not any(states):
                continue
            cost = len(LEAVES) + len(selected_supports)
            cost += sum(t[state] for t, state in zip(tables, states))
            gamma = min(gamma, cost)
    return gamma

seen, stack = {0}, [0]
while stack:
    for w in G[stack.pop()] - seen:
        seen.add(w)
        stack.append(w)
values = (gamma2(), whole_nu(), nu(frozenset(NA2)), len(U))
assert len(seen) == len(G) and values == (17, 14, 0, 2)
print("n, m:", len(G), sum(map(len, G.values())) // 2)
print("gamma2, mu, mu(G[N(A2)]), |U|:", values)
print("Counterexample:", values[0], ">", sum(values[1:]))
