#!/usr/bin/env python3
"""Search and check finite lattice-quotient certificates for plane tilings."""
import json
import sys
from functools import lru_cache
from path_search import free_shape

def orientations(p):
    r=set()
    for swap in (False,True):
        for a in (1,-1):
            for b in (1,-1):
                v=[(a*(y if swap else x),b*(x if swap else y)) for x,y in p]
                u=min(x for x,y in v); w=min(y for x,y in v)
                r.add(tuple(sorted((x-u,y-w) for x,y in v)))
    return sorted(r)

def shapes(n=6):
    r={((0,0),)}
    for k in range(1,n+1):
        yield sorted(r)
        r={free_shape(set(p)|{(x+dx,y+dy)}) for p in r for x,y in p
           for dx,dy in ((0,1),(0,-1),(1,0),(-1,0)) if (x+dx,y+dy) not in p}

def res(x,y,w,h,s):
    q,r=divmod(y,h)
    return (x-q*s)%w+w*r

def tile(p,w,h,s):
    A=w*h; full=(1<<A)-1
    rows={}
    for q in orientations(p):
        bare=tuple(res(x,y,w,h,s) for x,y in q)
        if len(set(bare))!=len(q): continue
        for v in range(h):
            for u in range(w):
                z=tuple((x+u,y+v) for x,y in q)
                mask=sum(1<<res(x,y,w,h,s) for x,y in z)
                rows.setdefault(mask,z)
    if not rows: return None
    by=[[] for _ in range(A)]
    for m in rows:
        for i in range(A):
            if m>>i&1: by[i].append(m)
    @lru_cache(None)
    def search(rem):
        if not rem: return ()
        pick=None
        for i,b in enumerate(by):
            if not rem>>i&1: continue
            viable=[m for m in b if m&rem==m]
            if not viable: return None
            if pick is None or len(viable)<len(pick): pick=viable
            if len(pick)==1: break
        for m in pick:
            sol=search(rem^m)
            if sol is not None: return (m,)+sol
        return None
    sol=search(full)
    return [rows[m] for m in sol] if sol is not None else None

def find(p, cap=12):
    n=len(p)
    for k in range(1,cap+1):
        a=k*n
        for w in sorted((x for x in range(1,a+1) if a%x==0), key=lambda x:abs(x-a//x)):
            h=a//w
            for s in range(w):
                r=tile(p,w,h,s)
                if r is not None:
                    return {'shape':p,'w':w,'h':h,'s':s,'tiles':r}
    raise ValueError(p)

def check(r):
    p=tuple(map(tuple,r['shape'])); w,h,s=(r[k] for k in ('w','h','s'))
    assert w>0 and h>0 and 0<=s<w
    assert all(free_shape(q)==p and len(q)==len(p) for q in r['tiles'])
    residues=[res(x,y,w,h,s) for q in r['tiles'] for x,y in q]
    assert sorted(residues)==list(range(w*h))
    return p

if __name__=='__main__':
    if len(sys.argv)>1:
        rows=[json.loads(x) for x in open(sys.argv[1]) if x.strip()]
        got=[check(r) for r in rows]
        assert len(got)==len(set(got)) and set(got)=={p for g in shapes() for p in g}
        print('Confirmed plane tilings of all 56 free polyominoes of sizes 1 through 6.')
    else:
        for g in shapes():
            for p in g:
                r=find(p)
                check(r)
                print(json.dumps(r),flush=True)
