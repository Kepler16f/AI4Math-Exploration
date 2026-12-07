#!/usr/bin/env python3
"""Verify and serialize f17_number_*txt candidates by connected subsets."""
import json,re,pathlib,sys
from functools import lru_cache
from collections import defaultdict
BASE=pathlib.Path(__file__).resolve().parent
DS=[(1,0),(-1,0),(0,1),(0,-1)]
def canon(sh):
    ans=[]
    for tr in (0,1):
        for sx in (-1,1):
            for sy in (-1,1):
                tmp=[((y if tr else x)*sx,(x if tr else y)*sy) for x,y in sh]
                x0=min(x for x,y in tmp)
                y0=min(y for x,y in tmp)
                ans.append(tuple(sorted((x-x0,y-y0) for x,y in tmp)))
    return min(ans)
def cells(mask,F):
    while mask:
        v=mask&-mask; mask ^=v
        yield F[v.bit_length()-1]
def packing(M,k):
    M=tuple(M)
    def go(k,i,used):
        if not k:return ()
        if len(M)-i<k:return None
        for j in range(i,len(M)-k+1):
            m=M[j]
            if m&used:continue
            sub=go(k-1,j+1,used|m)
            if sub is not None:return (m,)+sub
        return None
    return go(k,0,0)
def verify(P,F,k):
    if len(F)!=len(set(F)):raise Exception("not a set")
    N=len(F);ix={p:i for i,p in enumerate(F)}
    nbs=[]
    for x,y in F:
        nbs.append(sum(1<<ix[(x+dx,y+dy)] for dx,dy in DS if (x+dx,y+dy) in ix))
    @lru_cache(None)
    def near(mask):
        if not mask:return 0
        v=mask&-mask
        return nbs[v.bit_length()-1]|near(mask^v)
    fg=1
    while len(list(cells(fg,F)))<N:
        nxt=fg|near(fg)
        assert nxt!=fg,("disconnected",F)
        fg=nxt
    masks={1<<i for i in range(N)}
    rows=[];found=None;counter=[]
    for n in range(1,N//k+1):
        by=defaultdict(list)
        for m in masks:by[canon(list(cells(m,F)))].append(m)
        tie=0;ge=0
        for p,M in by.items():
            R=packing(M,k)
            if R is not None:
                ge+=1
                larger=packing(M,k+1) if n*(k+1)<=N else None
                if larger is None:
                    tie+=1
                    if p==P:found=[list(cells(r,F)) for r in R]
                    else:counter.append(p)
        rows.append([n,len(by),ge,tie])
        if n==N//k:break
        new=set()
        for m in masks:
            q=near(m)&~m
            while q:
                v=q&-q; q^=v
                new.add(m|v)
        masks=new
    if found is None or counter:raise Exception(("not a unique witness",P,F,k,counter,rows))
    return found,rows
def pts(s):
    return [tuple(map(int,t.split(','))) for t in s.strip(';').split(';')]
def main():
    algebra=BASE/'f17_alg_area16_new.json'
    A={}
    if algebra.exists():
        for a in json.loads(algebra.read_text())['hexominoes']:
            A[canon(a['target'])]={'id':a['id'],'area16WitnessCount':a['witnessCount']}
    rec={}
    for fn in sorted(BASE.glob('f17_number_*txt')):
        for row in fn.read_text().splitlines():
            m=re.fullmatch(r'FOUND (\d+) (\d+) (\d+) TARGET (\S+) FRAME (\S+)',row)
            if not m:continue
            i,n,k=map(int,m.group(1,2,3)); P,F=pts(m[4]),pts(m[5])
            assert len(P)==6 and len(F)==n
            P=canon(P)
            key=(P,n,k)
            rec.setdefault(key,{'cpp_id':i,'area':n,'copies':k,'target':P,'frame':F,'source_log':fn.name,
                                'algebra':A.get(P)})
    best={}
    for r in rec.values():
        key=tuple(r['target'])
        if key not in best or r['area']<best[key]['area']:best[key]=r
    for r in sorted(best.values(), key=lambda d:d['cpp_id']):
        r['target_packing'], r['sizes_shape_types_ge_threshold_eq_threshold']=verify(r['target'],r['frame'],r['copies'])
        print(r['cpp_id'],(r['algebra'] or {}).get('id'),r['area'],r['copies'])
    output=BASE/'f17_number_witnesses.json'
    output.write_text(json.dumps({'sources':[
        {'file':'f17_number_solver.cpp','args':[1,1000000]},
        {'file':'f17_number_gen.cpp','args':[3,600]},
        {'file':'f17_number_tight.cpp','args':[14,2000]}
    ],'note':'Verified independently by grouping connected frame subsets and exact set packing. Coordinates unscaled, edge adjacency, all rotations/reflections; size rows encode [size, occurring free shapes, shapes with pack ≥ k, shapes with pack = k].',
      'witnesses':sorted(best.values(),key=lambda d:d['cpp_id'])},indent=2)+'\n')
if __name__=='__main__':main()
