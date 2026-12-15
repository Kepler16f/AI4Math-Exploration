#!/usr/bin/env python3
"""Exact coefficients for Lens19Shifted.md.  Requires sympy; no floats."""
import sympy as sy
from math import comb

d = sy.Symbol('d')
R = sy.Rational
begin = R(25166,100000)
end = R(417,1000)
y = 1 - d
t = y**2
s = 4 - t
w = d-d**2/2-R(22,100)
z = R(1, 2) - (R(245,1000)-R(13,10)*w)*d
A = y*z**2/2
D = 2*A - (y + 2*z)/2
B = -z*z - 2*z*y + 3*A + (y + 2*z)/2
C = -1 + A - D
K = 1 + (R(1385,1000)+R(345,100)*w-20*w**2)*d
def check(name, p, strict=True):
    a = sy.Poly(p, d, domain='QQ')
    n = a.degree()
    low = 100
    for k in range(4):
        b=sy.Poly(a.as_expr().subs(d,begin+(d+k)*(end-begin)/4),d,domain='QQ')
        low=min(low,min(sum(b.nth(j)*comb(i,j)/comb(n,j) for j in range(i+1)) for i in range(n+1)))
    assert low > 0 or (not strict and low == 0), (name, low)
    print(name, 'degree', n, 'Bernstein lower bound >=', int(low*10**9), '/ 10^9')
check('B', B)
check('B+C*t', B+C*t, False)
G = sy.zeros(5)
G[0,0] = A*s*(1-s)
G[1,1] = t*(B+C*t)
G[0,1] = G[1,0] = (A*s+t*B+s*t*D)/6
for i in range(2,5):
    G[0,i] = G[i,0] = A*s/6
    G[1,i] = G[i,1] = B*t/6
G = (K*G).applyfunc(sy.expand)
q = G*sy.ones(5,1)
r = sum(q)
norm = 3*sum(x*x for x in G) - 2*sum(G[i,i]**2 for i in range(5))
dual = norm - 3*r**2/35 + R(2,5)*(sum(x*x for x in q) - r**2/5)
Z = R(19,14) + 2*R(57,35)*r + dual
check('budget', R(157,1000)+R(3,2)*w+6*w**2-Z)
check('K', K)
check('A lower', K*A-R(969,10000))
check('B lower', K*B-R(242,1000)-R(61,100)*w)

check('C lower', K*C+R(350,1000)+R(149,100)*w)
check('D lower', K*D+R(902,1000)+R(127,100)*w)
V=sy.Matrix(5,5,lambda i,j: sy.expand(G[i,j]+(1+2*(i==j))*((q[i]+q[j]-2*r/5)/15-r/35)))
U=R(12105,10000)-R(38,35)
L=R(11745,10000)-R(38,35)
for i,j in [(0,1),(0,2),(1,2),(2,3)]:
    check('offdiag upper '+str((i,j)), U-2*V[i,j])
    if (i,j)!=(0,1):
        check('offdiag lower '+str((i,j)),2*V[i,j]-L)
assert sy.expand(V[2,2]-V[2,3]-2*V[2,3])==0
S=sy.eye(5)+sy.ones(5,5)/2
P=sy.Matrix([[1,0,0,0,0],[0,1,0,0,0],[0,0,1,1,1]])
W=sy.Matrix([[t,-s,0,0,0],[0,0,1,1,1]])
for name,A in [('upper',P*(U*S-V)*P.T),('lower',W*(V-L*S)*W.T)]:
    for i in range(1,A.rows+1):
        check('diag '+name+' '+str(i),A[:i,:i].det())

