#!/usr/bin/env python3
"""Exact arithmetic and finite graph checks for the anchor-promotion proof.
Dependencies: Geo16C and Lens72, freshly replayed in the preceding recovery;
R15 section 3 (five-cycle energy bound). No floating arithmetic or optimizer.
Usage: python verify_promotions.py [path-to-graph-census]
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
from collections import Counter
import json, sys

c=F(5289,34168); t=F(1763,8542)
assert c==3*t/4

def bounds(r):
    s=1-(r-16)*t
    assert s>0 and 16<=r<=20
    return c/s,2*t/s

assert bounds(17)==(F(5289,27116),F(3526,6779))
assert bounds(18)==(F(1763,6688),F(1763,2508))
assert bounds(19)==(F(5289,13012),F(3526,3253))
assert bounds(20)==(F(5289,5960),F(1763,745))
assert bounds(18)[0]-F(37,144)==F(401,60192)>0
assert bounds(20)[0]>F(3,4)
print('PASS promoted energy bounds for 17,18,19,20 anchors')
print('PASS 18-pair contradiction margin',bounds(18)[0]-F(37,144))

# Uniqueness of an 8-vertex cubic triangle-free graph with alpha <= 3.
# A fixed vertex 0 has 3 independent neighbors A and 4 nonneighbors B.
# B has 3 edges; star is forbidden by alpha <= 3, so B is a path.
A=(1,2,3);B=(4,5,6,7);path={(4,5),(5,6),(6,7)}
allowed=[p for p in combinations(B,2) if p not in path]
assert allowed==[(4,6),(4,7),(5,7)]
solutions=[]
from itertools import product, permutations
for pairs in product(allowed,repeat=3):
    if Counter(x for p in pairs for x in p)!=Counter({4:2,5:1,6:1,7:2}):continue
    edges=path|{(0,a) for a in A}|{(a,b) for a,p in zip(A,pairs) for b in p}
    solutions.append(edges)
assert len(solutions)==6
W={tuple(sorted((i,(i+1)%8))) for i in range(8)}|{(i,i+4) for i in range(4)}
assert len(W)==12
for E in solutions:
    assert any({tuple(sorted((p[i],p[j]))) for i,j in E}==W for p in permutations(range(8)))
for i in range(8):
    e={i,(i+1)%8}
    N={v for v in range(8) if v not in e and all(tuple(sorted((v,u))) not in W for u in e)}
    assert len(N)==2 and tuple(sorted(N)) not in W
assert all(sum(i in e for e in W)==3 for i in range(8))
assert all(not all(tuple(sorted(p)) in W for p in combinations(T,2)) for T in combinations(range(8),3))
assert all(any(tuple(sorted(p)) in W for p in combinations(T,2)) for T in combinations(range(8),4))
print('PASS unique cubic order-eight type: Wagner graph; all 8 cycle edges protected')

h=lambda x:x**4-x*x/4
L=F(18,25);U=F(961,1000)
assert (U-L/2)**2-F(3,4)*(1-L*L)==F(1,10**6)>0
assert F(10,7)**2>2
assert (h(U)-h(L))/(U-L)<F(21,10)
assert h(U)/(U-F(1,2))<F(7,5)
# For average cycle/chord magnitudes a,b, PSD gives a+b<=3/2,
# a<= (6-b)/7. The two affine objective bounds meet at a=b=3/4.
ca=8*F(21,10);cb=4*F(7,5)
assert cb-ca/7>0 and cb-ca<0
assert (6-F(3,4))/7==F(3,2)-F(3,4)==F(3,4)
upper=F(3,32)+(8*(h(L)+F(21,10)*(F(3,4)-L))+4*F(7,5)*(F(3,4)-F(1,2)))/32
assert upper==F(2350433,12500000)
assert bounds(17)[0]-upper==F(594539693,84737500000)>0
print('PASS Wagner uniform energy upper',upper,'gap',bounds(17)[0]-upper)

# Per-edge near-antipode caps. Rational square-root upper bounds only.
# If a,b form a deep pair of magnitude >= g, every incident deep edge
# to a third vertex has magnitude <= beta(g) = g/2+sqrt(3(1-g*g)/4).
# At most one of the two edges can be deep. Selecting the better endpoint
# for a new safe anchor proves the weighted comparison in the report.
SCALE=10**6

def beta_upper(g):
    v=F(3,4)*(1-g*g)*SCALE*SCALE
    r=isqrt(v.numerator//v.denominator)
    if r*r<v:r+=1
    assert r*r>=v
    return min(F(1),g/2+F(r,SCALE))

def exclusion(r,k,d,g):
    C,K=bounds(r)
    return C-K*F(d,2*k)*h(beta_upper(g))>=F(3,4*k)

def generic18(g):
    C,K=bounds(18)
    return C-K*h(beta_upper(g))/2>=F(37,144)

assert generic18(F(998,1000))
assert exclusion(18,3,3,F(994,1000))
assert exclusion(17,4,4,F(996,1000))
assert bounds(18)[0]-bounds(18)[1]*h(beta_upper(F(9995,10000)))>=F(37,144)
print('PASS global near-antipode caps .998 (17 pairs), .994 (independent triple), .996 (16 pairs + independent four)')
print('PASS two disjoint deep pairs of magnitude >= .9995 excluded with 16 exact pairs')


def decode(g):
    n=ord(g[0])-63;E=[];k=0
    assert n in (7,9) and len(g)==1+(n*(n-1)//2+5)//6
    for j in range(1,n):
        for i in range(j):
            if ((ord(g[1+k//6])-63)>>(5-k%6))&1:E.append((i,j))
            k+=1
    return n,E


def ledger(census):
    rows=[]
    for n0 in (7,9):
        for row in (census/f'candidates-order{n0}.tsv').read_text().splitlines():
            m,g=row.split();n,E=decode(g);assert n==n0 and len(E)==int(m)
            eset=set(E)
            def edge(a,b):return tuple(sorted((a,b))) in eset
            r=18 if n==7 else 17;size=3 if n==7 else 4
            I=[T for T in combinations(range(n),size) if not any(edge(*p) for p in combinations(T,2))]
            protected=[(a,b) for a,b in E if any(not any(edge(*p) for p in combinations(T,2)) for T in combinations([i for i in range(n) if i not in (a,b) and not edge(a,i) and not edge(b,i)],2 if n==7 else 3))]
            for a,b in E:
                candidates=[]
                for T in I:
                    if a in T or b in T:continue
                    d=sum(edge(a,i) or edge(b,i) for i in T)
                    candidates.append((d,T))
                cap=998 if n==7 else 1000;mode='five-point' if n==7 else 'none';witness=[];d0=None
                if candidates:
                    d0,T=min(candidates)
                    # Binary search rational grid only for a sufficient bound;
                    # the exact final comparison, not optimality, is trusted.
                    lo,hi=721,1000
                    assert exclusion(r,size,d0,F(hi,1000))
                    while lo<hi:
                        mid=(lo+hi)//2
                        if exclusion(r,size,d0,F(mid,1000)):hi=mid
                        else:lo=mid+1
                    assert exclusion(r,size,d0,F(lo,1000))
                    if lo<cap:cap=lo;mode='independent';witness=list(T)
                lens=[e for e in protected if e!=(a,b) and set(e)&{a,b}]
                if lens and 961<cap:cap=961;mode='lens-neighbor';witness=list(lens[0])
                rows.append(dict(n=n,graph6=g,edge=[a,b],upper=cap,method=mode,witness=witness,independent_adjacent_count=d0))
    return rows

if len(sys.argv)>1:
    rows=ledger(Path(sys.argv[1]));assert len(rows)==2236
    for n in (7,9):
        rr=[r for r in rows if r['n']==n];print('order',n,'edges',len(rr),'cap methods',dict(sorted(Counter(r['method'] for r in rr).items())),'strict caps',sum(r['upper']<1000 for r in rr))
    if len(sys.argv)>2:Path(sys.argv[2]).write_text(json.dumps(rows,separators=(',',':'))+'\n')
print('ALL EXACT PROMOTION CHECKS PASSED')
