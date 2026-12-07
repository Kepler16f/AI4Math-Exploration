#!/usr/bin/env python3
"""Check every constructive upper bound and holelessness against periodic certificates."""
import json
from pathlib import Path
from periodic_tilings import check, shapes
from reservoir import placements, extreme

NEIGH=((1,0),(-1,0),(0,1),(0,-1))
def flood(start, allowed):
    seen={start}; todo=[start]
    for x,y in todo:
        for a,b in NEIGH:
            p=x+a,y+b
            if p not in seen and allowed(p):
                seen.add(p);todo.append(p)
    return seen

def holeless(F):
    x0=min(x for x,y in F)-1;x1=max(x for x,y in F)+1
    y0=min(y for x,y in F)-1;y1=max(y for x,y in F)+1
    visited=flood((x0,y0),lambda p: x0<=p[0]<=x1 and y0<=p[1]<=y1 and p not in F)
    return len(F)+len(visited)==(x1-x0+1)*(y1-y0+1)

catalog={check(r):r for r in map(json.loads,Path('plane_tilings.jsonl').read_text().splitlines())}
assert set(catalog)=={p for fam in shapes() for p in fam}
answers=list(map(json.loads,Path('reservoir_witnesses.jsonl').read_text().splitlines()))
seen=set()
for r in answers:
    P=tuple(map(tuple,r['target'])); assert len(P)==6 and P not in seen; seen.add(P)
    L=r['square']; assert L>0
    tile_rows=placements(catalog[P],L,*r['phase'],False,True)
    R={p for t in tile_rows for p in t}
    assert len(R)==6*len(tile_rows)
    assert all(any(0<=x<L and 0<=y<L for x,y in t) for t in tile_rows)
    assert all((x,y) in R for x in range(L) for y in range(L))
    A=set(map(tuple,r['added']))
    assert len(A)==6 and not A&R
    assert len({(x,y) for x,y in A if any((x+a,y+b) in R for a,b in NEIGH)})==1
    assert sum((x+a,y+b) in R for x,y in A for a,b in NEIGH)==1
    n=len(tile_rows)+1
    assert r['count']==n and r['area']==6*n
    for Q,cert in catalog.items():
        if len(Q)>=6: continue
        _,u,v=extreme(cert,L,True)
        pack=placements(cert,L,u,v,True,True)
        # Direct coordinate verification of the exhibited lower bound.
        pts={p for t in pack for p in t}
        assert len(pts)==len(Q)*len(pack)
        assert len(pack)>=r['smaller_lower']>n
        assert all(0<=x<L and 0<=y<L for x,y in pts)
    F=R|A; assert len(flood(next(iter(F)),F.__contains__))==len(F) and holeless(F)
assert len(seen)==35
print(f"Verified {len(seen)} holeless connected distinguishing frames, worst upper bound {max(r['area'] for r in answers)}.")
