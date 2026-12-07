#!/usr/bin/env python3
"""Existence witnesses from periodic tilings, with threshold bounds by exact counting."""
from pathlib import Path
import json
from periodic_tilings import check

def ceildiv(x,d): return -((-x)//d)

def placements(r,L,u,v,inside,collect=False):
    w,h,s=(r[x] for x in ('w','h','s')); out=[]; count=0
    for tile in r['tiles']:
        bbox=[min(z[i] for z in tile) for i in (0,1)]+[max(z[i] for z in tile) for i in (0,1)]
        x0,y0,x1,y1=bbox
        if inside:
            a=ceildiv(-v-y0,h); b=(L-1-v-y1)//h
        else:
            a=ceildiv(-v-y1,h); b=(L-1-v-y0)//h
        for j in range(a,b+1):
            X=u+j*s; Y=v+j*h
            if inside:
                intervals=[(ceildiv(-X-x0,w),(L-1-X-x1)//w)]
            else:
                intervals=[(ceildiv(-X-x,w),(L-1-X-x)//w) for x,y in tile if 0<=Y+y<L]
            last=None
            for left,right in sorted(intervals):
                if last is not None:left=max(left,last+1)
                if right<left: continue
                last=right;count+=right-left+1
                if collect:
                    out.extend(tuple((x+X+i*w,y+Y) for x,y in tile) for i in range(left,right+1))
    if collect:
        assert count==len(out)
        return out
    return count

def extreme(r,L,inside):
    opts=[(placements(r,L,u,v,inside),u,v) for v in range(r['h']) for u in range(r['w'])]
    return (max if inside else min)(opts)

if __name__=='__main__':
    pieces=[json.loads(s) for s in Path('plane_tilings.jsonl').read_text().splitlines()]
    for p in pieces:check(p)
    targets=[q for q in pieces if len(q['shape'])==6]
    smaller=[q for q in pieces if len(q['shape'])<6]
    best={}
    for L in range(1,80):
        if len(best)==len(targets) and L*L+6>6*max(c[0] for c in best.values()): break
        lower=min(extreme(q,L,True)[0] for q in smaller)
        for z,r in enumerate(targets):
            c,u,v=extreme(r,L,False)
            if c+1<lower and (z not in best or best[z][0]>c+1):
                best[z]=(c+1,L,lower,u,v)
    assert len(best)==35
    for z,r in enumerate(targets):
        n,L,lower,u,v=best[z]; tiles=placements(r,L,u,v,False,True)
        R={p for q in tiles for p in q}; assert len(R)==6*(n-1)
        assert all((x,y) in R for x in range(L) for y in range(L))
        rx=max(x for x,y in R); ry=max(y for x,y in R if x==rx)
        P=tuple(map(tuple,r['shape']))
        px=min(x for x,y in P); py=min(y for x,y in P if x==px)
        last=tuple((x+rx+1-px,y+ry-py) for x,y in P)
        E=sum((x+dx,y+dy) in R for x,y in last for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)))
        assert E==1 and not R.intersection(last)
        print(json.dumps({'target':P,'area':6*n,'count':n,'square':L,'smaller_lower':lower,
                         'phase':[u,v],'added':last}),flush=True)
