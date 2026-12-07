#!/usr/bin/env python3
"""A 79+6130-core certificate: t7-31 cannot distinguish at area 19.

Requires only Python 3 and uses whole-coordinate D4 shapes, not the historic
frame generator/catalogue. The single extra cell is deferred until the end.
"""
from collections import Counter
from itertools import combinations, product

D = ((1, 0), (0, 1), (-1, 0), (0, -1))
P = frozenset(((0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 2), (3, 2)))
A = P - {(1, 3)}                       # balanced L, also D7
B = P - {(3, 2)}                       # imbalanced branching piece, D20
C = P - {(0, 0)}                       # balanced branching piece, D29


def trim(points):
    left = min(x for x, y in points)
    bottom = min(y for x, y in points)
    return tuple(sorted((x-left, y-bottom) for x, y in points))


def orientations(points):
    return {
        trim(tuple((a*p[i], b*p[1-i]) for p in points))
        for i, a, b in product((0, 1), (-1, 1), (-1, 1))
    }


def key(points):
    return min(orientations(points))


def boundary(points):
    return {(x+a, y+b) for x, y in points for a, b in D} - set(points)


def translate(shape, p, anchor):
    return frozenset((x+p[0]-anchor[0], y+p[1]-anchor[1]) for x, y in shape)


OB = orientations(B)
OA = orientations(A)
OC = orientations(C)
KA = min(OA)
KC = min(OC)


def attach_B(points):
    """All canonical unions with a disjoint B touching these cells."""
    points = frozenset(points)
    vacant = boundary(points)
    for Z in OB:
        for q in Z:
            for p in vacant:
                translated = translate(Z, p, q)
                if points.isdisjoint(translated):
                    yield key(points | translated)


def placements(points, oriented):
    """Anchor the least cell of each shape orientation at a frame cell."""
    return {
        moving
        for Z in oriented
        for p in points
        for moving in (translate(Z, p, Z[0]),)
        if moving <= points
    }


def remainders(points, oriented):
    """Uncovered cells after choosing a disjoint pair."""
    return {
        points - S - T
        for S, T in combinations(placements(points, oriented), 2)
        if S.isdisjoint(T)
    }


def defect(points):
    return sum(1 - 2 * ((x+y) % 2) for x, y in points)


def complete(residual_families, possible_additions, donor_key, majority):
    """All p which, with some 5 residual cells, complete a balanced third donor."""
    return {
        p
        for R in residual_families
        for q in R
        if defect((q,)) == majority
        for p in possible_additions
        if key((R - {q}) | {p}) == donor_key
    }


def main():
    assert [abs(defect(Q)) for Q in (A, B, C)] == [0, 2, 0]
    assert all(len(P - Q) == 1 and len(Q) == 6 for Q in (A, B, C))
    U2 = set(attach_B(B))
    two_stats = Counter(
        (bool(remainders(frozenset(S), OA)), bool(remainders(frozenset(S), OC)))
        for S in U2
    )
    assert two_stats == {(False, False): 77, (True, False): 1, (False, True): 1}, two_stats
    print("Connected two-B cores, balanced full tilings:", dict(sorted(two_stats.items())))

    U3 = {G for F in U2 for G in attach_B(F)}
    assert len(U3) == 6130
    stage = Counter()
    hits = []
    pairs = []
    for U in U3:
        U = frozenset(U)
        delta = defect(U)
        if abs(delta) != 2:
            continue
        stage["defect-2 cores"] += 1
        ra = remainders(U, OA)
        if not ra:
            continue
        stage["A pair"] += 1
        rc = remainders(U, OC)
        if not rc:
            continue
        stage["A and C pairs"] += 1
        majority = delta // 2
        poss = {p for p in boundary(U) if defect((p,)) == -majority}
        pa, pc = complete(ra, poss, KA, majority), complete(rc, poss, KC, majority)
        stage["A completable"] += bool(pa)
        stage["C completable"] += bool(pc)
        stage["A and C separately completable"] += bool(pa) and bool(pc)
        if pa and pc:
            pairs.append((sorted(U), sorted(pa), sorted(pc)))
        hits.extend((sorted(U), p) for p in pa & pc)
    assert stage == {"defect-2 cores": 5968, "A pair": 2099,
                     "A and C pairs": 760, "A completable": 67,
                     "C completable": 84, "A and C separately completable": 2}, stage
    print("Connected three-B cores:", len(U3), dict(stage))
    for U, pa, pc in sorted(pairs):
        print("Distinct A/C completions:", U, pa, pc)
    assert not hits, hits
    print("No connected 19-cell frame admits three disjoint copies of each of A, B and C.")


if __name__ == "__main__":
    main()
