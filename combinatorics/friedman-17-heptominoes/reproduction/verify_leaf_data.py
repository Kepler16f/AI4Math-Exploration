#!/usr/bin/env python3
"""Verify C++ leaves by direct point placements and a separate exact solver."""
import itertools
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parent

def coords(txt):
    return frozenset(tuple(map(int,p.split(','))) for p in txt.split(';') if p)

def split_rows(path):
    records={}
    for row in path.read_text().splitlines():
        if not row.startswith('TIE F '):
            continue
        _,_,f,_,r,_,a,_,b=row.split()
        f,r,a,b=map(coords,(f,r,a,b))
        assert f not in records
        records[f]=r,a,b
    return records

def clean(s):
    x=min(p[0] for p in s); y=min(p[1] for p in s)
    return frozenset((u-x,v-y) for u,v in s)

def rotations(s):
    for xx in [-1,1]:
        for yy in [-1,1]:
            for flip in [False,True]:
                yield clean(frozenset((xx*y,yy*x) if flip else (xx*x,yy*y) for x,y in s))

def connected(s):
    frontier=[min(s)]; seen={frontier[0]}
    for x,y in frontier:
        for p in [(x-1,y),(x+1,y),(x,y-1),(x,y+1)]:
            if p in s and p not in seen:
                seen.add(p);frontier.append(p)
    return len(seen)==len(s)

def placements(f,s):
    out=set()
    for o in rotations(s):
        a,b=min(o)
        for x,y in f:
            w=frozenset((u+x-a,v+y-b) for u,v in o)
            if w<=f:out.add(w)
    return out

def choose(f,s,k):
    p=placements(f,s)
    return any(sum(map(len,c))==len(set().union(*c)) for c in itertools.combinations(p,k))

def main():
    a,b=(split_rows(ROOT/q) for q in ('t1_d0.out','t1_d1.out'))
    assert set(a)==set(b) and len(a)==77
    p=coords('0,1;1,0;1,1;1,2;1,3;2,1;3,1')
    donor=[p-{leaf} for leaf in p if connected(p-{leaf})]
    baddifferent=0
    for f in sorted(a,key=sorted):
        assert len(f)==19 and connected(f)
        assert choose(f,p,2) and not choose(f,p,3)
        assert all(choose(f,q,3) for q in donor)
        for r,A,B in (a[f],b[f]):
            assert connected(r) and r not in set(rotations(p))
            assert A.isdisjoint(B) and {A,B}<=placements(f,r)
            assert not choose(f,r,3)
        baddifferent += a[f] != b[f]
    print(f'Verified both lists: {len(a)} identical frame geometries; adjudicated {2*len(a)} marked exact-rival certificates, {baddifferent} different chosen markings.')
    for name in ('t0_d0.out','t0_d1.out','t0_d2.out'):
        txt=(ROOT/name).read_text()
        frame_masks=re.search(r'MASKS all_frames (.*?) target_pair_frames',txt)[1]
        assert '7:' not in frame_masks.split(',') and not re.search(r'(?:^|,)7:',frame_masks)
        assert 'all 0 good 0 ' in txt
    print('Both seven-cell and mandatory-deletion multiplicities checked for the 77 shared leaves; all three t7-31 logs report a zero three-donor intersection.')

if __name__=='__main__':
    main()
