#!/usr/bin/env python3
"""Alternative exact t7-107 area-19 proof using checkerboard cores.

Does not generate 19-cell frames indiscriminately and does not rely on any
rival-shape catalogue. Reuses the direct Python placement checker, not C++.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from verify_leaf_data import choose, connected, coords, placements, rotations, split_rows

ROOT = Path(__file__).resolve().parent
DIRS = ((-1, 0), (1, 0), (0, -1), (0, 1))
TARGET = coords('0,1;1,0;1,1;1,2;1,3;2,1;3,1')
IMB = TARGET - {(1, 3)}   # Triples must omit a minority cell.
BAL = TARGET - {(0, 1)}   # A balanced six-cell deletion.
RIVALS = tuple(map(coords, (
    '0,0;0,1;1,1;1,2;2,1;3,1',  # Bent Y, 6.
    '0,0;0,1;0,2;0,3;0,4',      # Straight 5.
    '0,0;0,1;1,1;1,2',          # Skew 4.
)))

def key(s):
    return min(rotations(s), key=sorted)

def bd(s):
    return {(x+a, y+b) for x,y in s for a,b in DIRS} - s

def place_at(orient, origin):
    x,y = origin
    return frozenset((x+u,y+v) for u,v in orient)

def possible_attach(s, extra_contact):
    for ori in set(rotations(IMB)):
        offsets = {(x-u,y-v) for x,y in extra_contact for u,v in ori}
        for offset in offsets:
            q = place_at(ori,offset)
            if s.isdisjoint(q):
                yield q

def attach_imb(s):
    return {key(s|q) for q in possible_attach(s,bd(s))}

def color(p):
    return (-1) ** ((p[0]+p[1]) % 2)

def defect(s):
    return sum(map(color,s))

def completions(u):
    du = defect(u)
    if abs(du) != 2:
        return set()
    majority = du // 2
    vacant = {p for p in bd(u) if color(p) == -majority}
    out=set()
    for a,b in combinations(placements(u,BAL),2):
        if not a.isdisjoint(b):
            continue
        rem = u-a-b
        for q in rem:
            if color(q) != majority:
                continue
            for p in vacant-out:
                if key((rem-{q})|{p}) == key(BAL):
                    out.add(p)
    return out

def ok(test,msg):
    if not test:
        raise ValueError(msg)

def main():
    ok(connected(TARGET) and connected(IMB) and connected(BAL), 'bad shape')
    ok(len(TARGET)==7 and len(IMB)==len(BAL)==6,'bad cardinality')
    ok(abs(defect(IMB))==2 and defect(BAL)==0,'bad parity assumptions')
    u2 = attach_imb(key(IMB))
    u2good = {s for s in u2 if choose(s,BAL,2)}
    u3 = {w for s in u2 for w in attach_imb(s)}
    conn = set()
    for u in u3:
        for p in completions(u):
            conn.add(key(u|{p}))
    # If a triple of IMB copies gives a disconnected core, a size-6
    # component cannot contain a full BAL copy (unequal absolute defect).
    # Two full BAL copies must fit off the spare, so the remaining
    # component must be a connected double-IMB core packing BAL twice.
    disc = set()
    for s in u2good:
        for p in bd(s):
            neigh = {(p[0]+x,p[1]+y) for x,y in DIRS}
            for q in possible_attach(s|{p},neigh):
                if bd(q)&s:
                    continue  # This core is connected, dealt with above.
                f=s|{p}|q
                if p in completions(f-{p}):
                    disc.add(key(f))
    full = conn|disc
    ok(len(u2)==22 and len(u3)==668,'wrong core census')
    ok(len(full)==78,'wrong area19 two-donor intersection')
    ok(all(connected(f) and choose(f,IMB,3) and choose(f,BAL,3) for f in full),
       'incorrect candidate')
    survivors={f for f in full if choose(f,TARGET,2)}
    ok(survivors==set(split_rows(ROOT/'t1_d1.out')),
       'mismatch with independent list')
    stats=Counter()
    for f in survivors:
        mask=tuple(i for i,r in enumerate(RIVALS) if choose(f,r,2) and not choose(f,r,3))
        ok(bool(mask),'surviving strict candidate')
        stats[mask]+=1
    print('connected two-IMB cores =',len(u2),'; with a balanced pair =',len(u2good))
    print('connected three-IMB cores =',len(u3))
    print('two-donor frames via connected cores =',len(conn),
          '; via disconnected cores =',len(disc),
          '; overlap =',len(conn&disc),'; union =',len(full))
    print('target-pair survivors =',len(survivors),'; exact rival-index sets =',dict(sorted(stats.items())))
    print('All rejected. The 77 candidate geometries equal the independent alternate-donor list.')

if __name__ == '__main__':
    main()
