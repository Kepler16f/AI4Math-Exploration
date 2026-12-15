#!/usr/bin/env python3
"""Rational Bernstein proof extending Lens72 below 1/2.
Uses its exact shifted-spectrum bound (B) as a previously replayed premise.
No numerical solver or floating point arithmetic is used in this checker.
"""
import sympy as sy
from math import comb
R=sy.Rational
d=sy.Symbol('d'); y=1-d;t=y*y;s=4-t
U=R(12105,10000)-R(38,35);L=R(11745,10000)-R(38,35)
S=sy.eye(5)+sy.ones(5,5)/2
P=sy.Matrix([[1,0,0,0,0],[0,1,0,0,0],[0,0,1,1,1]])
W=sy.Matrix([[t,-s,0,0,0],[0,0,1,1,1]])
# endpoints for piecewise linear z,K. The [-.07,0] piece uses original parameters.
points=[(R(-7,100),R(53140,100000),R(85834,100000)),(R(-8,100),R(53761,100000),R(84715,100000)),(R(-9,100),R(54416,100000),R(83609,100000)),(R(-10,100),R(55105,100000),R(82520,100000)),(R(-11,100),R(55496,100000),R(81391,100000)),(R(-12,100),R(55885,100000),R(80271,100000)),(R(-124,1000),R(56045,100000),R(79827,100000))]
segments=[(R(-7,100),R(0),R(1,2)-R(24,100)*d,1+R(135,100)*d)]
for (a,za,ka),(b,zb,kb) in zip(points,points[1:]):
    segments.append((b,a,zb+(za-zb)*(d-b)/(a-b),kb+(ka-kb)*(d-b)/(a-b)))

def bern_min(poly,lo,hi,parts=8):
    p=sy.Poly(poly,d,domain='QQ');n=p.degree()
    if n==0:return p.nth(0)
    c=[p.nth(j) for j in range(n+1)];answer=None
    for k in range(parts):
        a=lo+(hi-lo)*R(k,parts);b=(hi-lo)/parts
        # direct power expansion of p(a+b*x), then power-to-Bernstein conversion
        c1=[sum(c[j]*comb(j,i)*a**(j-i) for j in range(i,n+1))*b**i for i in range(n+1)]
        x=min(sum(c1[j]*R(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1))
        answer=x if answer is None else min(answer,x)
    return answer

def verify(lo,hi,z,K):
    A=y*z*z/2;D=2*A-(y+2*z)/2;B=-z*z-2*z*y+3*A+(y+2*z)/2;C=-1+A-D
    G=sy.zeros(5);G[0,0]=A*s*(1-s);G[1,1]=t*(B+C*t);G[0,1]=G[1,0]=(A*s+t*B+s*t*D)/6
    for i in range(2,5):G[0,i]=G[i,0]=A*s/6;G[1,i]=G[i,1]=B*t/6
    G=(K*G).applyfunc(sy.expand);q=G*sy.ones(5,1);r=sum(q)
    norm=3*sum(x*x for x in G)-2*sum(G[i,i]**2 for i in range(5))
    Z=R(19,14)+2*R(57,35)*r+norm-3*r*r/35+R(2,5)*(sum(x*x for x in q)-r*r/5)
    V=sy.Matrix(5,5,lambda i,j:sy.expand(G[i,j]+(1+2*(i==j))*((q[i]+q[j]-2*r/5)/15-r/35)))
    # When d<=0, q_abs<=1 (p+q_abs<=1), so B+C>=0 suffices.
    tests=[('B',B,True),('B+C',B+C,False),('K',K,True),('A',A,True),('y',y,True),('s',s,True),('budget',R(157,1000)-Z,True)]
    for i,j in [(0,1),(0,2),(1,2),(2,3)]:
        tests.append((f'offdiag upper {i},{j}',U-2*V[i,j],True))
        if (i,j)!=(0,1):tests.append((f'offdiag lower {i},{j}',2*V[i,j]-L,True))
    assert sy.expand(V[2,2]-3*V[2,3])==0
    for name,M in [('upper',P*(U*S-V)*P.T),('lower',W*(V-L*S)*W.T)]:
        for i in range(1,M.rows+1):tests.append((f'diag {name} {i}',M[:i,:i].det(method='domain-ge'),True))
    bounds=[]
    for name,p,strict in tests:
        b=bern_min(p,lo,hi);assert b>0 if strict else b>=0,(lo,hi,name,b)
        bounds.append((name,int(sy.floor(10**12*b))))
    print(f'PASS [{lo},{hi}] '+str(bounds),flush=True)
    return len(tests)*8

count=0
for lo,hi,z,K in segments:count+=verify(lo,hi,z,K)
assert min(a for a,b,z,K in segments)==R(-124,1000)
gamma=1-(1+R(124,1000))**2/2
assert gamma==R(46039,125000)
print('PASS: forbidden |dot| in [',gamma,',1/2]; polynomial/subinterval tests:',count)
