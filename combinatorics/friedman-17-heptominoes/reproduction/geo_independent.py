#!/usr/bin/env python3
"""Verification of three fixed rival classes on the 77 candidate coordinates.

No oriented-shape placement matcher is used: connected cell subsets are
generated directly from frame cells, and classified by exact D4 coordinates.
This tests individual contents, not enumeration coverage of the source list.
"""
from collections import Counter,defaultdict
from functools import lru_cache
import itertools
from pathlib import Path

def key(cells):
    candidates=[]
    for swapped,xneg,yneg in itertools.product((False,True),repeat=3):
        tr=[(y,x) if swapped else (x,y) for x,y in cells]
        tr=[(-x if xneg else x,-y if yneg else y) for x,y in tr]
        lo=min(x for x,y in tr),min(y for x,y in tr)
        candidates.append(tuple(sorted((x-lo[0],y-lo[1]) for x,y in tr)))
    return min(candidates)

P=((0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(3,1))
deletions=tuple(frozenset(P)-{q} for q in ((0,1),(1,3)))
rivals=(
    ((0,0),(0,1),(1,1),(1,2),(2,1),(3,1)),
    tuple((0,y) for y in range(5)),
    ((0,0),(0,1),(1,1),(1,2)),
)
classes=[key(t) for t in (P,*deletions,*rivals)]
assert len(set(classes))==6

def masks_of_classes(frame):
    adj=[sum(1<<i for i,(a,b) in enumerate(frame) if abs(a-x)+abs(b-y)==1)
         for x,y in frame]
    cur={1<<i for i in range(len(frame))}
    classes_by_size=defaultdict(set)
    for K in classes: classes_by_size[len(K)].add(K)
    out=defaultdict(list)
    def indices(v):
        while v:
            d=v&-v
            yield d.bit_length()-1
            v^=d
    for size in range(1,8):
        if size in classes_by_size:
            for m in cur:
                K=key([frame[i] for i in indices(m)])
                if K in classes_by_size[size]:
                    out[K].append(m)
        if size<7:
            nex=set()
            for m in cur:
                around=0
                for i in indices(m): around|=adj[i]
                for j in indices(around&~m): nex.add(m|(1<<j))
            cur=nex
    return out

def maxpack(family):
    @lru_cache(None)
    def search(i,eligible):
        if not eligible:return 0
        a,*tail=eligible
        return max(1+search(i+1,tuple(b for b in tail if not a&b)),
                   search(i+1,tuple(tail)))
    return search(0,tuple(family))

frames=[]
first=Counter()
candidate_file=Path(__file__).with_name('geo_classify.out')
for l in candidate_file.read_text().splitlines():
    if not l.startswith('KEEP '):continue
    raw=l.split()[1]
    frame=tuple(tuple(map(int,q.split(','))) for q in raw.strip(';').split(';'))
    assert len(set(frame))==19
    frames.append(key(frame))
    masks=masks_of_classes(frame)
    counts=[maxpack(masks[K]) for K in classes]
    assert counts[:3]==[2,3,3], (frame,counts)
    first[next(i for i,n in enumerate(counts[3:]) if n==2)]+=1
assert len(frames)==len(set(frames))==77
assert first=={0:62,1:13,2:2}
print("77 distinct candidate sign classes independently checked; first exact-two rival:",dict(sorted(first.items())))
