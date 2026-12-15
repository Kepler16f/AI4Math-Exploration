from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement
import json
from pathlib import Path

def tr(A): return list(map(list,zip(*A)))
def matmul(A,B):
    BT=tr(B)
    return [[sum(x*y for x,y in zip(a,b)) for b in BT] for a in A]
def mv(A,b): return [sum(x*y for x,y in zip(a,b)) for a in A]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def solve(A,B):
    n=len(A); k=len(B[0]); C=[list(map(F,a))+list(map(F,b)) for a,b in zip(A,B)]
    for i in range(n):
        j=next(j for j in range(i,n) if C[j][i]); C[i],C[j]=C[j],C[i]
        a=C[i][i]; C[i]=[c/a for c in C[i]]
        for j in range(n):
            if j==i: continue
            a=C[j][i]
            if a: C[j]=[c-a*d for c,d in zip(C[j],C[i])]
    assert [r[:n] for r in C]==eye(n)
    return [r[n:] for r in C]
def inv(A): return solve(A,eye(len(A)))
def shift(A,t): return [[a-t*(i==j) for j,a in enumerate(r)] for i,r in enumerate(A)]
def scale(A,t): return [[a*t for a in r] for r in A]
def add(A,B): return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def pd(A):
    C=[list(map(F,r)) for r in A]; n=len(C)
    assert C==tr(C)
    for k in range(n):
        p=C[k][k]
        if p<=0: return False
        for i in range(k+1,n):
            for j in range(k+1,n): C[i][j]-=C[i][k]*C[k][j]/p
    return True
def gram(Z,M=None): return matmul(Z,tr(Z)) if M is None else matmul(matmul(Z,M),tr(Z))
def h(t): return t**4-t*t/4
def H(G): return [[h(t) for t in row] for row in G]
def energy(G): return sum(map(sum,H(G)))/F(len(G)**2)
def hminus(G,c,margin=F(0)):
    return shift([[h(t)-c for t in row] for row in G],margin)
def deep(i,j): return (i-j)%7 in (1,6)
def allpairs(G): return [(i,j,G[i][j]) for i,j in combinations(range(7),2)]
def check_geom(G):
    assert all(G[i][i]==1 for i in range(7))
    for i,j,t in allpairs(G):
        assert -1<=t<F(-1,2) if deep(i,j) else abs(t)<=F(1,2)
def edges(G): return [t for i,j,t in allpairs(G) if deep(i,j)]
def shallow(G): return [t for i,j,t in allpairs(G) if not deep(i,j)]
def stereographic(p,D=10000):
    s=sum(t*t for t in p);return [F(D*D-s,D*D+s)]+[F(2*D*t,D*D+s) for t in p]

