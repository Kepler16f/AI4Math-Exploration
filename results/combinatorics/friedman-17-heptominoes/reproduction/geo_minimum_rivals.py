#!/usr/bin/env python3
"""Three 19-cell frames certify that any fixed list of t7-107 rivals
covering all candidates needs at least three types.

This independent implementation tests all connected subsets through area 9,
not a supplied catalogue, orientation placements, or labels from C++.
"""
from collections import defaultdict
from itertools import combinations,product

LITERAL=[
    '0,1;0,4;0,7;1,0;1,1;1,2;1,3;1,4;1,5;1,6;1,7;1,8;1,9;2,1;2,4;2,7;3,1;3,4;3,7;',
    '0,1;0,6;1,0;1,1;1,2;1,3;1,6;2,1;2,2;2,3;2,4;2,5;2,6;2,7;2,8;3,1;3,3;3,6;4,3;',
    '0,1;1,1;2,0;2,1;2,2;2,3;3,1;3,2;3,3;3,4;4,3;5,2;5,3;6,0;6,1;6,2;6,3;7,2;8,2;',
]
P={(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(3,1)}
deletions=[P-{(0,1)},P-{(1,3)}]
I5={(0,y) for y in range(5)}
S4={(0,0),(0,1),(1,1),(1,2)}
F5={(0,0),(0,1),(1,1),(1,2),(2,1)}
Y6={(0,0),(0,1),(1,1),(1,2),(2,1),(3,1)}

def canon(cells):
    keys=[]
    for swap,sx,sy in product((0,1),(1,-1),(1,-1)):
        q=[(sx*y,sy*x) if swap else (sx*x,sy*y) for x,y in cells]
        lo=min(x for x,y in q),min(y for x,y in q)
        keys.append(tuple(sorted((x-lo[0],y-lo[1]) for x,y in q)))
    return min(keys)

def indices(m):
    while m:
        p=m&-m
        yield p.bit_length()-1
        m ^= p

def probe(family,k):
    # Distinct arrangements of positive area have distinct masks.
    if k==0:return True
    for i,x in enumerate(family[:len(family)-k+1]):
        if probe([a for a in family[i+1:] if not a&x],k-1):
            return True
    return False

def rival_keys(F):
    n=len(F)
    A=[sum(1<<j for j,(u,v) in enumerate(F) if abs(u-x)+abs(v-y)==1) for x,y in F]
    s={1<<i for i in range(n)}
    probes={}
    for k in range(1,n+1):
        all_masks=defaultdict(list)
        if k<=n//2:
            for m in s:
                all_masks[canon([F[i] for i in indices(m)])].append(m)
            for q,f in all_masks.items():
                probes[q]=(probe(f,2),probe(f,3))
        if k==n: assert s=={(1<<n)-1}, 'not connected'
        else:
            t=set()
            for m in s:
                neighbors=0
                for i in indices(m):neighbors|=A[i]
                for j in indices(neighbors&~m): t.add(m|(1<<j))
            s=t
    assert probes[canon(P)]==(True,False)
    assert all(probes[canon(q)]==(True,True) for q in deletions)
    return {q for q,exact in probes.items() if exact==(True,False) and q!=canon(P)}

groups=[]
for raw in LITERAL:
    F=tuple(tuple(map(int,r.split(','))) for r in raw.strip(';').split(';'))
    assert len(F)==len(set(F))==19
    groups.append(rival_keys(F))
assert groups[0]=={canon(I5)}
assert groups[1]=={canon(S4),canon(F5)}
assert canon(Y6) in groups[2]
assert len(groups[2])==24
assert all(not a&b for a,b in combinations(groups,2))
print('Three mutually disjoint exact-two-rival type sets:',*[len(g) for g in groups])
