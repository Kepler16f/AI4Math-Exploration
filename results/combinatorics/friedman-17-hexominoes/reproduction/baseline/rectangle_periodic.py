#!/usr/bin/env python3
"""A separate 630-cell witness for the 2x3 rectangle."""
from pathlib import Path
from periodic_tilings import check
from reservoir import ceildiv
import json
W,H=24,26
assert W%3==0 and H%2==0
P=tuple((x,y) for x in range(2) for y in range(3))
assert W*H%6==0
# R = [0,23] x [0,25]. Attach P with its lowest left corner at (24,25).
R={(x,y) for x in range(W) for y in range(H)}
attach={(x+W,y+H-1) for x,y in P}
assert not (R&attach)
assert sum((x+a,y+b) in R for x,y in attach for a,b in ((1,0),(-1,0),(0,1),(0,-1)))==1
n=len(R)//6+1

def exhibited(r,u,v,swap):
    W0,H0=(H,W) if swap else (W,H)
    w,h,s=(r[x] for x in ('w','h','s'));out=[]
    for tile in r['tiles']:
        x,y=zip(*tile)
        for j in range(ceildiv(-v-min(y),h),(H0-1-v-max(y))//h+1):
            X=u+j*s;Y=v+j*h
            for i in range(ceildiv(-X-min(x),w),(W0-1-X-max(x))//w+1):
                q=tuple((x+X+i*w,y+Y) for x,y in tile)
                out.append(tuple((y,x) for x,y in q) if swap else q)
    return out
lower=[]
for r in map(json.loads,Path('plane_tilings.jsonl').read_text().splitlines()):
    q=check(r)
    if len(q)>=6:continue
    sol=max((exhibited(r,u,v,sw) for u in range(r['w']) for v in range(r['h']) for sw in (False,True)),key=len)
    distinct={p for a in sol for p in a}
    assert len(distinct)==len(q)*len(sol) and distinct<=R and len(sol)>n
    lower.append(len(sol))
assert len(lower)==21
print(json.dumps({'target':P,'area':len(R|attach),'count':n,'rect':[W,H],
                  'smaller_lower':min(lower),'added':sorted(attach)}))
