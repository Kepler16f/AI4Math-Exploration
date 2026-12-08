"""Independent A081097 adversarial replay; Python 3.8+, standard library.
No import from the original verifier. Uses y-seed bounds, Bareiss determinants,
factored congruence counts, direct two-floor checks, and deliberate mutations.
"""
from math import isqrt, gcd
from fractions import Fraction

PARAMS=(2,5,13)
ROWS={
    5:[([6,2,-2,0],-1),([7,-1,0,0],-1),([4,0,-4,1],0),([2,-1,0,0],0)],
    13:[([23,-23,1,0,0,0,0],0),([0,0,450,-450,0,0,1],0),
        ([2,-1,0,0,0,0,0],0),([23,0,-23,1,0,0,0],0),
        ([4,43,0,-7,0,0,0],-3),([23,-23,1,0,0,0,0],0),
        ([4,43,-7,0,0,0,0],-3)]}

def check(cond,message):
    if not cond: raise ValueError(message)

def congruent_unit(m):
    # Standard continued-fraction convergents, norm +1 first, square if needed.
    a0=isqrt(m); a=a0; b,c=0,1; x0,x1,y0,y1=0,1,1,0
    while True:
        x0,x1=x1,a*x1+x0; y0,y1=y1,a*y1+y0
        if x1*x1-m*y1*y1==1:
            if x1%m==1: return x1,y1
            return x1*x1+m*y1*y1,2*x1*y1
        b=c*a-b; c=(m-b*b)//c; a=(a0+b)//c

def seeds_by_y(m,u,v):
    check(u*u-m*v*v==1 and u%m==1 and v>0,"inadmissible multiplier")
    roots=[]
    for D in (m-1,2*m-1):
        # In 0<x and inverse x<=0, z lies in (sqrt(D),eta sqrt(D)].
        # y=(z+D/z)/(2sqrt(m)) therefore y<=u sqrt(D/m).
        for y in range(1,isqrt((u*u*D)//m)+1):
            w=m*y*y-D
            if w<=0: continue
            x=isqrt(w)
            if x*x==w and (x+1)%m==0:
                check(u*x-m*v*y<=0,"not a minimal positive representative")
                roots.append((x,y))
    roots.sort()
    return roots

def at(m,u,v,ss,j):
    q,r=divmod(j,len(ss)); x,y=ss[r]
    w=v if q>=0 else -v
    for _ in range(abs(q)): x,y=u*x+m*w*y,w*x+u*y
    return x,y

def exact_det(M):
    a=[list(r) for r in M]; last=1; sign=1
    for k in range(len(a)-1):
        h=next((i for i in range(k,len(a)) if a[i][k]),None)
        if h is None:return 0
        if h!=k:a[h],a[k]=a[k],a[h];sign=-sign
        pivot=a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                z=pivot*a[i][j]-a[i][k]*a[k][j]
                q,r=divmod(z,last)
                check(r==0,"non-exact Bareiss division")
                a[i][j]=q
            a[i][k]=0
        last=pivot
    return sign*a[-1][-1]

def hankel(v,k):
    return exact_det([v[j:j+k] for j in range(k)])

def gcd_degree_mod7(a,b):
    def trim(v):
        while v and not v[-1]: v.pop()
        return v
    a=trim([x%7 for x in a]); b=trim([x%7 for x in b])
    while b:
        inv=pow(b[-1],5,7)
        while len(a)>=len(b):
            shift=len(a)-len(b); c=a[-1]*inv%7
            for j,z in enumerate(b):a[shift+j]=(a[shift+j]-c*z)%7
            trim(a)
        a,b=b,a
    return len(a)-1

def literal(m,n):
    u=isqrt(m*n*n)
    return n+isqrt(m*(n*u)**2)==m*n*n

def floor_bridge(m,n):
    x=m*n-1; y=isqrt(m*n*n)
    return m*y*y-x*x in (m-1,2*m-1)

def factored_count(m):
    def factors(q):
        p=2
        while p*p<=q:
            e=0
            while q%p==0:q//=p;e+=1
            if e:yield p,e
            p+=1
        if q>1:yield q,1
    B1=B2=1
    for p,e in factors(m-1): B1*=((1 if e==1 else 2*e-1) if p==2 else e+1)
    for p,e in factors(2*m-1): B2*=e+1 if p%8 in (1,7) else (1-e%2)
    return B1+B2

def brute_count(m):
    return sum(sum((r*r-m)%q==0 for r in range(q))
               for D in (m-1,2*m-1)
               for g in range(1,isqrt(D)+1) if D%(g*g)==0
               for q in (D//(g*g),))

def check_rows(m,u,v,ss,rows):
    check(len(ss)==len(rows),"missing phase")
    for j,(c,k) in enumerate(rows):
        target=at(m,u,v,ss,j)
        prev=[at(m,u,v,ss,j-1-i) for i in range(len(c))]
        trial=tuple(sum(coef*pt[a] for coef,pt in zip(c,prev)) for a in (0,1))
        check(target==trial,"phase vector equality fails")
        check(m*k==1-sum(c),"affine constant differs")

def expect_fail(fn,label):
    try: fn()
    except ValueError: print("Rejected mutation:",label)
    else: raise RuntimeError("mutation survived: "+label)

def main():
    candidates=[]
    for m in range(2,501):
        if isqrt(m)**2==m:continue
        b=factored_count(m)
        check(b==brute_count(m),"two orbit bounds disagree")
        if 2*b+1>m:candidates.append(m)
    check(candidates==[2,5,13],"wrong exhaustive small cutoff candidates")
    print("Count methods agree for nonsquares up to 500; only candidates:",candidates)
    # This catches the old e=1 2-adic overcount. m=3 is the exact threshold.
    check(factored_count(3)==1 and 2*factored_count(3)+1==3,"m=3 boundary")
    expect_fail(lambda:check(factored_count(3)==2,"e=1 cannot contribute 2"),
                "off-by-one 2-adic local factor at m=3")
    # Using a proper power of the least unit leaves sequence intact but
    # multiplies the orbit count, so B_m cannot bound that inflated count.
    u0,v0=congruent_unit(2)
    u1,v1=u0*u0+2*v0*v0,2*u0*v0
    s0=seeds_by_y(2,u0,v0);s1=seeds_by_y(2,u1,v1)
    check(s0==[(1,1)] and s1==[(1,1),(7,5)],"nonminimal-unit stress setup")
    check([at(2,u0,v0,s0,j) for j in range(12)]==
          [at(2,u1,v1,s1,j) for j in range(12)],"nonminimal-unit enumeration mismatch")
    expect_fail(lambda:check(len(s1)<=factored_count(2),"bound requires least unit"),
                "apply orbit-count bound to a proper power")
    tested=0; hits=0
    for m in range(2,251):
        if isqrt(m)**2==m:continue
        for n in range(1,20001):
            b=literal(m,n)
            check(b==floor_bridge(m,n),"floor/Pell mismatch")
            tested+=1;hits+=b
        u,v=congruent_unit(m)
        if u>5000:continue  # Direct seed comparison stays fast; bound proved separately.
        ss=seeds_by_y(m,u,v)
        generation=[]
        for j in range(500):
            x,y=at(m,u,v,ss,j);n=(x+1)//m
            if n>20000:break
            generation.append(n)
        else:raise RuntimeError("direct reproduction ran out of terms")
        check(generation==[n for n in range(1,20001) if literal(m,n)],
              "positive seed enumeration / phase order mismatch")
    print("Exact literal tests:",tested,"hits:",hits)
    for m in PARAMS:
        u,v=congruent_unit(m); ss=seeds_by_y(m,u,v); R=len(ss)
        check(R=={2:1,5:4,13:7}[m],"wrong number of seeds")
        rows=[at(m,u,v,ss,j) for j in range(8*R+10)]
        terms=[(x+1)//m for x,y in rows]
        check(all(literal(m,n) for n in terms),"a generated term fails source")
        differences=[b-a for a,b in zip(terms,terms[1:])]
        ha=hankel(differences,2*R);hh=hankel(terms,2*R+1)
        check(ha!=0 and hh!=0,"zero determinant")
        D=[1]+[0]*(R-1)+[-2*u]+[0]*(R-1)+[1]
        N=[sum(D[k]*differences[j-k] for k in range(j+1)) for j in range(2*R)]
        check(gcd_degree_mod7(D,N)==0,"unexpected centered GF cancellation mod 7")
        if m==13: check(ha%11==hh%11==0, "mod 11 negative control")
        print("m =",m,"R =",R,"exact affine Hankel =",ha,"exact homogeneous Hankel =",hh,
              "residues mod 7 =",ha%7,hh%7,"; difference GF gcd degree mod 7 = 0")
        # Independent test of rational two-lag existence at each phase.
        for j in range(R):
            x,y=at(m,u,v,ss,j)
            a,b=at(m,u,v,ss,j-1); c,d=at(m,u,v,ss,j-2)
            det=a*d-b*c
            check(det!=0,"dependent lag pair")
            f=Fraction(x*d-y*c,det); g=Fraction(a*y-b*x,det)
            check(g!=0,"order is less than two at one phase")
            for k in range(j+2*R,j+5*R,R):
                check(terms[k]==f*terms[k-1]+g*terms[k-2]+(1-f-g)/m,
                      "rational phase rule mismatch")
        if m not in ROWS:continue
        rr=ROWS[m]
        check_rows(m,u,v,ss,rr)
        odd=[j for j,(x,y) in enumerate(ss) if (x+y)%2]
        check(len(odd)==1,"integer lower bound lost its single odd phase")
        j=odd[0]
        check((sum(at(m,u,v,ss,j))%2==1) and
              all(sum(at(m,u,v,ss,j-k))%2==0 for k in range(1,R)),
              "parity obstruction failed")
        altered=rr[:];altered[0]=(rr[0][0],rr[0][1]+1)
        expect_fail(lambda:check_rows(m,u,v,ss,altered),str(m)+" wrong constant")
        altered=rr[:]; c0,k0=rr[0]; altered[0]=([c0[0]+m]+c0[1:],k0-1)
        # This mutation still satisfies the modular constant check but changes the vector.
        expect_fail(lambda:check_rows(m,u,v,ss,altered),str(m)+" wrong coefficient with adjusted constant")
        expect_fail(lambda:check(gcd(m,R)>1 or 2*R<=m,
                                 "m is coprime to orbit period; constant lower bound applies"),
                    str(m)+" assumes period m always works at order m")
        expect_fail(lambda:check_rows(m,u,v,ss,rr[1:]+rr[:1]),str(m)+" phase offset")
        expect_fail(lambda:check_rows(m,u,v,ss[:-1],rr),str(m)+" missing seed")
    expect_fail(lambda:seeds_by_y(5,9,4),"norm-one unit reverses congruence")
    print("Independent certificate passed.")

if __name__=="__main__":main()
