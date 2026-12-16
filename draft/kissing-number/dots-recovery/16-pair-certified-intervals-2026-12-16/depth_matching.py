#!/usr/bin/env python3
"""Exact integer bounds for disjoint strong deep edges in a hypothetical
16-anchored C9. Depends on 0.720 < min(s) < 0.775 and s_i <= 0.961
(angular bound from Lens72); also on Geo16C and adjacent angles.
No floating-point arithmetic.
"""
from itertools import product
from bisect import bisect_right
from fractions import Fraction as F
if not __debug__:raise RuntimeError("Assertions required")
d=1000;den=4*d**4
def hv(t):return 4*t**4-d*d*t*t
V=list(range(720,961))
# Root interval i covers [v_i/1000,(v_i+1)/1000]. If max finite edge = .961
# the last interval ends there. Restriction s_i<=t requires only l_i<=t.
def adj(a,b):
    x=2*a*b-d*d
    return x<=0 or x*x<=4*(d*d-a*a)*(d*d-b*b)
end=[sum(adj(a,b)for b in V)for a in V]
assert all(end[i]>=end[i+1]for i in range(len(end)-1))
assert all((k<end[i])==adj(a,b)for i,a in enumerate(V)for k,b in enumerate(V))
vneg=-(den*100)
B=(81*F(5289,34168)-F(27,4))/2
def score(high,patterns=[(0,)*9]):
    M=vneg
    for pat in patterns:
      hs=[[(hv(a+1)if h else hv(min(a+1,high))) if h or a<=high else vneg for a in V]for h in pat]
      for s,a0 in enumerate(V):
        if a0>775:break
        score0=hv(min(a0+1,775));pg=[vneg]*len(V);pg[s]=score0
        if pat[0] or score0<0:continue
        for comp in hs[1:]:
            p=[];m=vneg
            for x in pg:m=max(m,x);p.append(m)
            pg=[p[k-1]+v if k else vneg for k,v in zip(end,comp)]
        M=max(M,max(pg[:end[s]],default=vneg))
    return M
def match(x):
    n=0;skip=False
    for t in x[1:]:
        hit=bool(t) and not skip
        n+=hit;skip=hit
    return n
def patterns(m):
    P=[(0,)+x for x in product((0,1),repeat=8)if match((0,)+x)<=m]
    return [x for x in P if not any(x!=y and all(a<=b for a,b in zip(x,y))for y in P)]
for threshold,matching,expected in [(839,2,2887203026088),(823,3,2887286917623)]:
    v=score(threshold,patterns(matching-1))
    assert F(v,den)==F(expected,10**12)
    assert v<den*B
    print("PASS",matching,"disjoint deep edges >",
          F(threshold,1000),"; sum h bound if not",F(v,den))
