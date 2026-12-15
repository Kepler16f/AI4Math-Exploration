#!/usr/bin/env python3
"""Independent exact verifier of a C9 near-contact cover tree.
Uses only integer/rational arithmetic, not the generating code or a solver.
Premises: fully replayed Lens72 and Geo16C theorems.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys
N=9;L,U,ETA=F(18,25),F(961,1000),F(3,200)
E=[(i,(i+1)%N) for i in range(N)]
C=[(i,(i+2)%N) for i in range(N)]
D=[(i,(i+3)%N) for i in range(N)]
A=[(i,(i+4)%N) for i in range(N)]
assert len({tuple(sorted(e)) for e in E+C+D+A})==36
for i,j in E:
    S=[k for k in range(N) if k not in (i,j) and all((k-x)%N not in (1,N-1) for x in (i,j))]
    assert any(all((a-b)%N not in (1,N-1) for a,b in combinations(T,2)) for T in combinations(S,3))
assert (U-L/2)**2>F(3,4)*(1-L*L)
assert 2*L*L-1>ETA
assert (1-2*ETA)**2>2*(1-L)
# State 0,1,2 denotes nominal shallow product -1/2,0,+1/2.
def interval(state):
    t=F(state-1,2)
    return max(F(-1,2),t-ETA),min(F(1,2),t+ETA)

def upper(forms,states):
    assert len(states)==18
    assert all(isinstance(w,int) and w>0 and len(v)==N and all(isinstance(x,int) for x in v) for w,v in forms)
    def M(i,j):return sum(w*v[i]*v[j] for w,v in forms)
    z=F(sum(M(i,i) for i in range(N)))
    for i,j in E:
        m=2*M(i,j);z-=m*(L if m>=0 else U)
    for i,j in C:
        m=2*M(i,j);z+=m*(F(1,2) if m>=0 else F(1,2)-ETA)
    for k,(i,j) in enumerate(D+A):
        m=2*M(i,j);allowed=states[k]
        z+=max(m*(interval(s)[1] if m>=0 else interval(s)[0]) for s in allowed)
    return z

def orbit(s):
    a,b=s[:N],s[N:]
    return {''.join(a[(i+k)%N] for i in range(N))+''.join(b[(i+k)%N] for i in range(N)) for k in range(N)} | {''.join(a[(k-i-3)%N] for i in range(N))+''.join(b[(k-i-4)%N] for i in range(N)) for k in range(N)}

special={
'001001001211211211':[
(419266541709717,[1,-1,0,1,-1,0,1,-1,0]),
(9136348106,[1,1,1,0,-1,-1,-1,-1,0]),
(17398170,[3890,3890,1753,3890,3890,1753,3890,3890,1753]),
(6596197,[534,-2003,-3325,-4738,-3145,522,4204,5148,2803]),
(6595426,[5163,4788,1317,-2119,-4129,-3538,-3044,-659,2221])],
'001010111211111111':[
(93488134358687,[0,0,0,1,1,1,1,0,0]),
(7600020035511,[0,1,1,1,1,0,0,-1,-1]),
(16534634,[-3648,-2031,3437,3283,-2030,-1683,5090,5056,-1239]),
(18369864,[681,-5009,-4528,-1291,-384,2394,1095,3363,5822])]
}
for s,forms in special.items():
    assert s==min(orbit(s))
    z=upper(forms,[(int(c),) for c in s]);assert z<0
    print('PASS exceptional PSD',s,z)
# Final orbit: all-ones quadratic form bounds the sum of deep magnitudes.
s0='000010101212111111';assert s0==min(orbit(s0))
a=F(N,2)+F(N,2)+sum(interval(int(c))[1] for c in s0)
h=lambda x:x**4-x*x/4
slope=(h(U)-h(L))/(U-L)
# h is convex on [L,U], since h''=12x^2-1/2>0.
assert 12*L*L-F(1,2)>0
energy=F(3,4*N)+F(2,N*N)*(N*h(L)+slope*(a-N*L))
assert a==F(181,25) and energy==F(51249980273,337500000000) < F(5289,34168)
print('PASS exceptional energy',s0,energy,'threshold',F(5289,34168))

path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('c9_tree.txt')
lines=path.read_text().splitlines();kind,*js=lines[0].split();order=list(map(int,js));assert kind=='ORDER' and sorted(order)==list(range(18))
rad=[2 if j<N else 3 for j in order];trie={};counts=Counter();coverage=0
# Check prefix disjointness directly; a covered full assignment cannot occur twice.
for line in lines[1:]:
    tag,prefix,*rest=line.split();assert tag in ('R','O') and 0<len(prefix)<=18
    digits=list(map(int,prefix));assert all(0<=v<rad[k] for k,v in enumerate(digits))
    node=trie
    for v in digits:
        assert 'leaf' not in node
        node=node.setdefault(v,{})
    assert not node;node['leaf']=True
    ways=1
    for r in rad[len(digits):]:ways*=r
    coverage+=ways
    states=[tuple(range(2 if j<N else 3)) for j in range(18)]
    for k,v in enumerate(digits):states[order[k]]=(v,)
    if tag=='R':
        v=list(map(int,rest));assert len(v)==N
        assert upper([(1,v)],states)<0,(prefix,v)
        counts['integer leaves']+=1
    else:
        assert not rest and len(digits)==18
        s=''.join(str(x[0]) for x in states);rep=min(orbit(s))
        assert rep in special or rep==s0,(prefix,s,rep)
        counts[rep]+=1
assert coverage==2**9*3**9
assert counts=={'integer leaves':5338,'000010101212111111':9,'001001001211211211':3,'001010111211111111':18}
print('PASS complete prefix-disjoint cover of',coverage,'assignments')
print('PASS leaf counts',dict(sorted(counts.items())))
print('PASS robust C9 contact-domain exclusion at radius',ETA,'without rank restriction')
