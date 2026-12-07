#!/usr/bin/env python3
"""Independently certify identifying frames via connected masks and exact set packing.
Usage: python3 verify.py witnesses.jsonl. Coordinates are zero-based (x,y).
Python standard library only; no geometric classification assumed.
"""
import json, sys
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from path_search import free_shape

def cells(ascii_grid):
    rows=ascii_grid.split('/')
    return tuple((x,y) for y,row in enumerate(rows) for x,c in enumerate(row) if c in '#AB')

def info(points,target,k):
    points=tuple(sorted(map(tuple,points))); target=free_shape(tuple(map(tuple,target)))
    n=len(points)
    if len(set(points))!=n or len(set(target))!=len(target):
        raise ValueError('Duplicate cells')
    adj=[sum(1<<j for j,(u,v) in enumerate(points) if abs(x-u)+abs(y-v)==1) for x,y in points]
    adj_t=[sum(1<<j for j,(u,v) in enumerate(target) if abs(x-u)+abs(y-v)==1) for x,y in target]
    def connected(ad):
        seen=1
        while True:
            new=seen
            for i,a in enumerate(ad):
                if seen>>i&1: new|=a
            if seen==new: return seen==(1<<len(ad))-1
            seen=new
    assert connected(adj) and connected(adj_t),(points,target)
    groups=defaultdict(list)
    cur={1<<i for i in range(n)}
    for sz in range(1,n//k+1):
        for mask in cur:
            q=tuple(points[i] for i in range(n) if mask>>i&1)
            groups[free_shape(q)].append(mask)
        if sz==n//k: break
        nex=set()
        for mask in cur:
            bits=0; tmp=mask
            while tmp:
                b=tmp&-tmp;tmp^=b
                bits|=adj[b.bit_length()-1]
            bits&=~mask
            while bits:
                b=bits&-bits;bits^=b
                nex.add(mask|b)
        cur=nex
    def packlim(masks,sz,stop):
        masks=tuple(sorted(set(masks)))
        @lru_cache(None)
        def pick(j, avail, need):
            if need<=0: return ()
            if avail.bit_count()<sz*need: return None
            for ii in range(j,len(masks)):
                m=masks[ii]
                if m&avail==m:
                    tail=pick(ii+1,avail^m,need-1)
                    if tail is not None: return (m,)+tail
            return None
        return pick(0,(1<<n)-1,stop)
    witnesses={}
    for q,masks in groups.items():
        if len(q)==1:
            if n==k:witnesses[q]=tuple(masks)
            continue
        if len(masks)<k: continue
        exact=packlim(masks,len(q),k)
        if exact is not None and packlim(masks,len(q),k+1) is None:
            witnesses[q]=exact
    if set(witnesses)!={target}:
        raise ValueError(('Target not uniquely distinguished',target,'ties',list(witnesses),points))
    copies=[tuple(points[i] for i in range(n) if m>>i&1) for m in witnesses[target]]
    return {'area':n,'count':k,'connected_types_examined':len(groups),'target':target,'frame':points,'copies':copies}

def run(inputs):
    for filename in inputs:
        for i,line in enumerate(Path(filename).read_text().splitlines(),1):
            if not line.strip() or line.startswith('#'): continue
            record=json.loads(line)
            t=record['target']; f=record['frame']
            try:
                proof=info(cells(f) if isinstance(f,str) else f,cells(t) if isinstance(t,str) else t,record['count'])
            except Exception:
                print(f'FAILED {filename}:{i}',file=sys.stderr); raise
            print(json.dumps(proof),flush=True)
if __name__=='__main__':
    run(sys.argv[1:])
