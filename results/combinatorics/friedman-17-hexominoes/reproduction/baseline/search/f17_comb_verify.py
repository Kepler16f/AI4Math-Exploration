#!/usr/bin/env python3
"""Standalone witness verifier; brute subsets, tuple D4 keys, and disjointness.
Input lines (from C++ scanner --witnesses): WITNESS id pieceRows frameRows.
This verifies witnesses only, not exhaustiveness of the C++ scanner.
"""
import collections
import itertools
import sys

def cells(rows):
    rs = rows.split('/')
    assert rs and all(len(r) == len(rs[0]) for r in rs)
    return tuple((x,y) for y,r in enumerate(rs) for x,c in enumerate(r) if c=='#')

def normalize(pts):
    x0=min(x for x,y in pts); y0=min(y for x,y in pts)
    return tuple(sorted((x-x0,y-y0) for x,y in pts))

def canonical(pts):
    return min(normalize(tuple((sx*(y if swap else x),sy*(x if swap else y)) for x,y in pts))
               for swap in (False,True) for sx in (-1,1) for sy in (-1,1))

def is_connected(mask, adjacency):
    seed=mask & -mask
    seen=seed
    while seed:
        bit=seed&-seed; seed^=bit
        nextmask=adjacency[bit.bit_length()-1] & mask & ~seen
        seen |= nextmask; seed |= nextmask
    return seen == mask

def has_pack2_not3(placements, n, k):
    has2=False
    for i,p in enumerate(placements):
        for j,q in enumerate(placements[:i]):
            if p&q: continue
            if n<3*k: return True
            has2=True
            pq=p|q
            if any(not (pq&t) for t in placements[:j]): return False
    return has2

def check(piece, frame):
    frame=cells(frame); n=len(frame)
    adjacency=tuple(sum(1<<j for j,(x2,y2) in enumerate(frame) if abs(x-x2)+abs(y-y2)==1)
                    for x,y in frame)
    assert is_connected((1<<n)-1,adjacency)
    piece=canonical(cells(piece)); assert len(piece)==6
    who=[]
    for k in range(2, n//2+1):
        groups=collections.defaultdict(list)
        for indexes in itertools.combinations(range(n),k):
            mask=sum(1<<i for i in indexes)
            if is_connected(mask,adjacency):
                groups[canonical(tuple(frame[i] for i in indexes))].append(mask)
        who.extend(q for q,placements in groups.items() if has_pack2_not3(placements,n,k))
    assert who==[piece],(piece,frame,who)

def main():
    seen=set(); stats=collections.Counter()
    for line in open(sys.argv[1]):
        if not line.startswith('WITNESS '): continue
        _,tid,t,f=line.split()
        key=canonical(cells(f))
        assert key not in seen
        seen.add(key)
        check(t,f)
        stats[tid]+=1
    assert seen
    print('All witnesses verified:',len(seen),'target counts:',dict(stats))
if __name__=='__main__':
    main()
