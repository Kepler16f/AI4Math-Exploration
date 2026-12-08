#!/usr/bin/env python3
"""Independent finite I5 relaxation; see I5Complete.lean and EXCLUSIONS.md."""

from functools import cache
from itertools import product

@cache
def cells(x, y, vertical):
    return frozenset((x + i * (not vertical), y + i * vertical) for i in range(5))

def clipped_check(w, h):
    @cache
    def halo(t):
        a = cells(*t)
        return frozenset(
            (x + dx, y + dy)
            for x, y in a for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))
            if 0 <= x + dx < w and 0 <= y + dy < h and (x + dx, y + dy) not in a
        )

    patch = [(x, y) for y in range(min(h, 7)) for x in range(min(w, 7))]
    owners = {}
    tiles = []
    nodes = 0

    def visit():
        nonlocal nodes
        nodes += 1
        p = next((p for p in patch if p not in owners), None)
        if p is None:
            return True
        x, y = p
        for vertical in (False, True):
            t = x, y, vertical
            # Any other anchor of a bar covering p lies earlier in the
            # anchored patch and hence would overlap an earlier tile.
            a = cells(*t)
            if any(i >= w or j >= h or (i, j) in owners for i, j in a):
                continue
            owners.update((c, t) for c in a)
            tiles.append(t)
            for b in tiles:
                outer = halo(b)
                degree = len({owners[c] for c in outer if c in owners})
                if degree > 4 or (degree < 3 and outer.issubset(owners)):
                    break
            else:
                if visit():
                    return True
            tiles.pop()
            for c in a:
                del owners[c]
        return False

    return visit(), nodes

rows = []
for w, h in product(range(1, 13), repeat=2):
    viable, nodes = clipped_check(w, h)
    assert not viable, (w, h, nodes)
    rows.append(nodes)
print(f"I5 no surviving prefix in {len(rows)} clipped sizes: {sum(rows)} nodes, max {max(rows)}")
