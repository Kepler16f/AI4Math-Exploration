#!/usr/bin/env python3
from depth_cert import *
from fractions import Fraction as F
# For incident deep edges, their other endpoints are shallow.
# Given one magnitude b>=.72, the other a <= b/2+sqrt(3(1-b*b)/4)
# <= .36+sqrt(.3612) < .961 (monotonically decreasing for b>=.5).
assert (F(961,1000)-F(72,100)/2)**2-F(3,4)*(1-F(72,100)**2)==F(1,10**6)
rows=json.loads((HERE/'cycle_caps.json').read_text())
for r in rows:
    n,E=decode(r['graph6'])
    assert len(E)==n and all(sum(i in e for e in E)==2 for i in range(n))
    assert len(graph_conditions(n,E))==n
    assert [tuple(x['edge']) for x in r['rows']]==E
    for x in r['rows']:
        k=x['k'];w=x['w'];ex=tuple(x['edge'])
        assert len(w)==n and min(w)>=0 and sum(w)==W
        num=DIAG*sum(y*y for y in w)+sum(2*w[i]*w[j]*kernel(961 if (i,j)==ex else k) for i,j in E)
        assert num*(27116 if n==7 else 34168)<=5289*DEN*W*W
    print('PASS',r['graph6'],'one-exception threshold',min(x['k'] for x in r['rows']),'/1000')
