#!/usr/bin/env python3
"""Exact robust C7 contact-domain exclusion, no numerical dependencies.
Premise: Lens72 for 19 safe lines (previously fully replayed).
All shallow Gram entries within 3/200 of {-1/2,0,1/2} are excluded.
"""
from itertools import product
from fractions import Fraction as F

N=7
E=[(i,(i+1)%N) for i in range(N)]
C=[(i,(i+2)%N) for i in range(N)]
D=[(i,(i+3)%N) for i in range(N)]
L,U,ETA=F(18,25),F(961,1000),F(3,200)
# Protected edges: in C7 each edge has two mutually safe common nonneighbors.
for i,j in E:
    S=[k for k in range(N) if k not in (i,j) and all((k-x)%N not in (1,N-1) for x in (i,j))]
    assert any((k-l)%N not in (1,N-1) for k in S for l in S if k!=l)
# Triangle bound gives depth < U when the incident depth is > L.
assert (U-L/2)**2 > F(3,4)*(1-L*L)
# Two-step shallow products > 2L^2-1 > ETA; hence they round to +1/2.
assert 2*L*L-1>ETA
# A +1/2 three-step chord would give dot with the sum of a deep pair >=1-2ETA.
assert (1-2*ETA)**2>2*(1-L)

def orbit(b):
    return {tuple(b[(i+k)%N] for i in range(N)) for k in range(N)} | {tuple(b[(k-i)%N] for i in range(N)) for k in range(N)}

witnesses={
'0000000':[0,1,2,2,0,-2,-2],
'0000001':[1,2,2,0,-2,-2,0],
'0000011':[2,1,0,-2,-2,0,2],
'0000111':[1,2,0,-2,0,2,1],
'0001001':[0,0,1,1,0,0,1],
'0001011':[0,0,1,1,0,0,1],
'0001111':[0,0,1,1,0,0,1],
'0010011':[0,1,2,0,0,2,1],
'0010101':[0,0,1,0,0,1,1],
'0010111':[0,1,2,0,0,2,1],
'0011011':[0,0,2,1,0,1,2],
'0011111':[0,0,2,1,0,1,2],
'0101011':[0,0,1,1,0,0,1],
'0101111':[1,2,0,0,2,1,0],
'0110111':[0,1,2,0,0,2,1],
'0111111':[0,0,2,1,0,1,2],
'1111111':[0,0,2,1,0,1,2],
}
rows={b:[(1,v)] for b,v in witnesses.items()}
rows['0000101']=[
(163631,[-1641,1792,6432,-398,-6430,-918,3220]),
(3204132,[-3051,1017,6455,308,-6455,-1689,1838]),
(7958,[4178,3529,2907,-2670,-2899,2318,6382]),
(663280,[1872,3132,4996,-1911,-4999,1038,5657]),
(160283,[-5073,-3513,-1677,2887,1672,-2802,-6335]),
(209493,[-6375,-2666,2051,2837,-2053,-3534,-4826]),
]
all_patterns=set(product((0,1),repeat=N));reps={min(orbit(b)) for b in all_patterns}
assert len(reps)==18 and set(rows)=={''.join(map(str,b)) for b in reps}
covered=set()
for b in sorted(rows):
    bits=tuple(map(int,b));covered.update(orbit(bits));vlist=rows[b]
    assert all(isinstance(w,int) and w>0 and len(v)==N and all(isinstance(x,int) for x in v) for w,v in vlist)
    def M(i,j):return sum(w*v[i]*v[j] for w,v in vlist)
    # Sum w v^T G v is nonnegative for any PSD Gram G.
    # Compute its sharp upper bound on the specified coordinate box.
    upper=F(sum(M(i,i) for i in range(N)))
    for i,j in E:
        m=2*M(i,j);upper-=m*(L if m>=0 else U)
    for i,j in C:
        m=2*M(i,j);upper+=m*(F(1,2) if m>=0 else F(1,2)-ETA)
    for bit,(i,j) in zip(bits,D):
        m=2*M(i,j);a,z=(F(-1,2),F(-1,2)+ETA) if bit else (-ETA,ETA)
        upper+=m*(z if m>=0 else a)
    assert upper<0,(b,upper)
    print(b,'forms',len(vlist),'upper',upper,'PASS')
assert covered==all_patterns
print('PASS 128 contact patterns / 18 dihedral representatives / 23 integer quadratic forms')
print('PASS robust radius',ETA,'in all 14 shallow Gram entries; no rank assumption')
