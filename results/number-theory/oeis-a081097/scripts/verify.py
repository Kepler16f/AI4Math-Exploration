"""Exact finite certificates for the A081097 recurrence classification.
Python 3.8+; standard library, no floating point or external dependencies.
"""
from itertools import combinations
from math import gcd, isqrt

def orbit_bound(m):
    total = 0
    for D in (m-1, 2*m-1):
        for g in range(1, isqrt(D)+1):
            if D % (g*g) == 0:
                Q = D//(g*g)
                total += sum((r*r-m) % Q == 0 for r in range(Q))
    return total

def seed_data(m, u, v):
    assert u > 1 and v > 0 and u*u-m*v*v == 1 and u % m == 1
    s = []
    for D in (m-1, 2*m-1):
        for x in range(m-1, isqrt(v*v*m*D)+1, m):
            z, r = divmod(x*x+D, m)
            y = isqrt(z)
            if r == 0 and y*y == z:
                assert y > 0
                s.append((x,y,D))
    s.sort()
    assert all(x<x1 and y<y1 for (x,y,_),(x1,y1,_) in zip(s,s[1:]))
    x,y,_=s[0]
    assert s[-1][0] < u*x+m*v*y
    return s

def terms(m,u,v,s,layers=9):
    s=s[:]; out=[]
    for _ in range(layers):
        for x,y,D in s:
            n,r=divmod(x+1,m)
            assert r==0 and n>0 and D in (m-1,2*m-1)
            # Recheck against both original floors using only integer arithmetic.
            inner=isqrt(m*n*n)
            assert inner==y and n+isqrt(m*n*n*inner*inner)==m*n*n
            out.append(n)
        s=[(u*x+m*v*y,v*x+u*y,D) for x,y,D in s]
    assert all(a<b for a,b in zip(out,out[1:]))
    return out

def det_mod(a,p):
    a=[[x%p for x in row] for row in a]
    d=1
    for i in range(len(a)):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None: return 0
        if i!=j: a[i],a[j]=a[j],a[i];d=-d
        w=a[i][i]; d=d*w%p
        for j in range(i+1,len(a)):
            c=a[j][i]*pow(w,p-2,p)%p
            for k in range(i,len(a)): a[j][k]=(a[j][k]-c*a[i][k])%p
    return d%p

def hankel(a,k,p):
    assert len(a)>=2*k-1
    return det_mod([[a[i+j] for j in range(k)] for i in range(k)],p)

def vector(m,u,v,s,j):
    q,r=divmod(j,len(s))
    x,y,_=s[r]
    w=v if q>=0 else -v
    for _ in range(abs(q)): x,y=u*x+m*w*y,w*x+u*y
    return x,y

def lattice_index(vectors):
    # Full-rank column lattice in Z^2: gcd of its two-by-two minors.
    return gcd(*(x*w-y*z for (x,y),(z,w) in combinations(vectors,2)))

def extra_checks(m,u,v,s):
    R=len(s)
    expected={2:2,5:4,13:7}[m]
    for L in range(2,expected+1):
        memberships=[]
        for j in range(R):
            prev=[vector(m,u,v,s,j-k) for k in range(1,L+1)]
            z=vector(m,u,v,s,j)
            idx=lattice_index(prev)
            assert idx>0
            memberships.append(idx==lattice_index(prev+[z]))
        assert all(memberships)==(L==expected)
    explicit={
        2:[({1:6,2:-1},-2)],
        5:[({1:6,2:2,3:-2},-1),({1:7,2:-1},-1),
           ({1:4,3:-4,4:1},0),({1:2,2:-1},0)],
        13:[({1:23,2:-23,3:1},0),({3:450,4:-450,7:1},0),
            ({1:2,2:-1},0),({1:23,3:-23,4:1},0),
            ({1:4,2:43,4:-7},-3),({1:23,2:-23,3:1},0),
            ({1:4,2:43,3:-7},-3)],
    }[m]
    for j,(coefs,c) in enumerate(explicit):
        a=vector(m,u,v,s,j)
        assert a==tuple(sum(coef*vector(m,u,v,s,j-lag)[t]
                            for lag,coef in coefs.items()) for t in (0,1))
        assert 1-sum(coefs.values())==m*c
    print(f"  arbitrary-period integer affine min={expected}")
    for d in range(1,R+1):
        if R%d: continue
        L=2*R//d
        for r in range(d):
            # Either target and L-1 lags or all L lags form a full basis.
            for shift in (0,1):
                matrix=[]
                for j in range(r,R,d):
                    cols=[vector(m,u,v,s,j-k) for k in range(shift,L+shift)]
                    matrix.extend(map(list,zip(*cols)))
                assert det_mod(matrix,101)!=0
        print(f"  rational affine min for gcd(period,R)={d}: {L}")

def main():
    # The proof's analytic bound covers every m >= 54.
    candidates={}
    for m in range(2,54):
        if isqrt(m)**2==m: continue
        b=orbit_bound(m)
        if 2*b+1>m: candidates[m]=b
    assert candidates=={2:1,5:4,13:7},candidates
    print("Finite exceptions to the homogeneous upper-bound test:",candidates)
    for m,(u,v) in {2:(3,2),5:(161,72),13:(842401,233640)}.items():
        s=seed_data(m,u,v)
        R=len(s); assert R==candidates[m]
        a=terms(m,u,v,s)
        d=[y-x for x,y in zip(a,a[1:])]
        assert all(a[j+2*R]-2*u*a[j+R]+a[j]==(2-2*u)//m
                   for j in range(len(a)-2*R))
        h,h1=hankel(d,2*R,101),hankel(a,2*R+1,101)
        assert h and h1
        # Independent small-value membership check.
        endpoint=20000
        brute=[n for n in range(1,endpoint+1)
               if n+isqrt(m*n*n*isqrt(m*n*n)**2)==m*n*n]
        assert a[-1]>endpoint and brute==[n for n in a if n<=endpoint]
        print(f"m={m}; R={R}; seeds={s}")
        print(f"  affine min={2*R}; homogeneous min={2*R+1}; "
              f"Hankel residues mod 101: differences={h}, sequence={h1}")
        extra_checks(m,u,v,s)
    print("All exact finite certificates passed.")

if __name__=="__main__":
    main()
