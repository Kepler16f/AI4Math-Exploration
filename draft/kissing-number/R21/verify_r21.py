#!/usr/bin/env python3
"""Exact R21 full-rank sphere-shift certificate; Python stdlib only."""
if not __debug__: raise RuntimeError('Run without -O')
from exact import *
from math import isqrt
from functools import lru_cache
import sys
CASE=sys.argv[1] if len(sys.argv)>1 else "full"
assert CASE in ("full","zero")
SCALE=10**10
def lo(x):
    x=F(x); assert x>=0
    return F(isqrt(x.numerator*SCALE*SCALE//x.denominator),SCALE)
def hi(x):
    a=lo(x); return a if a*a==x else a+F(1,SCALE)
def norm2(v):return dot(v,v)
def vecadd(a,b):return [x+y for x,y in zip(a,b)]
def vecsub(a,b):return [x-y for x,y in zip(a,b)]
def adddiag(A,s):return [[x+s*(i==j) for j,x in enumerate(row)] for i,row in enumerate(A)]
DAT=json.loads(Path(__file__).with_name('shift_data.json' if CASE=='full' else 'zero_data.json').read_text()); Z=[stereographic(p) for p in DAT['ps']]; a=[F(x,10**6) for x in DAT['a']]
if CASE=='zero':
    t=F(DAT['lift_t']); hh=2*t/(1+t*t);cc=(1-t*t)/(1+t*t); pattern=DAT['lift_pattern']
    Z=[[x*(cc if j else 1) for x in z]+[hh*j] for z,j in zip(Z,pattern)]
    assert mv(Z,[F(0)]*4+[1/hh])==pattern
    assert 1/(2*hh)>1
G=gram(Z); check_geom(G); assert sum(a)==1 and min(a)>0
FLOOR=F(19,500) if CASE=="full" else F(7,200)
HFLOOR=F(1,1000) if CASE=="full" else F(1,200)
assert pd(shift(matmul(tr(Z),Z),FLOOR))
assert pd(hminus(G,F(3,16),HFLOOR))
EPS=F(1,100) if CASE=="full" else F(1,125)
INNER=F(1,100000) if CASE=="full" else F(1,10000)
DEN=48000;NLEV=60
assert F(NLEV,DEN)<F(3,256)*min(a)
assert F(6,7)**2<F(3,4)
assert F(6,7)**2*(1+F(6,7))/(16*(1-F(6,7)))>12*F(3,64)
# For every 4-plane, at least one actual row is farther than .04 from it.
assert FLOOR>7*(EPS+F(1,25))**2
assert 7*INNER*2*F(7,2)<HFLOOR
assert max(edges(G))+2*INNER<F(-1,2) and max(map(abs,shallow(G)))+2*INNER<F(1,2)
weak=max(sum(z[k]**2 for k in (0,1,4)) for z in Z)
assert weak<(F(1,2)-EPS)**2
print('weak squared',float(weak),flush=True)
patterns=[p for p in product((-1,0,1),repeat=7) if next((x for x in p if x),0)>=0]
assert len(patterns)==1094 and [list(p) for p in patterns]==DAT['patterns']
assert len(DAT['shifts'])==len(patterns)
cache={}; prof=[]; dmin=None; raw_min_pattern=None
for i,p in enumerate(patterns):
    key=tuple(x!=0 for x in p)
    if key not in cache:
        w=[7*aj*(12 if k else 1) for aj,k in zip(a,key)]
        WZ=[[wi*t for t in z] for wi,z in zip(w,Z)]
        A=matmul(tr(Z),WZ); Ai=inv(A);assert pd(A)
        cache[key]=(w,WZ,A,Ai)
    w,WZ,A,Ai=cache[key]; b=mv(tr(WZ),p);v=mv(Ai,b);raw_d=sum(wi*t*t for wi,t in zip(w,p))-dot(b,v)
    assert raw_d==sum(wi*(t-dot(z,v))**2 for wi,t,z in zip(w,p,Z))>=0
    if any(p) and (dmin is None or raw_d<dmin):dmin=raw_d;raw_min_pattern=p
    s=F(DAT['shifts'][i],10**6); As=adddiag(A,s)
    assert pd(As), (i,s)
    Asi=inv(As);vs=mv(Asi,b);c=[x/2 for x in vs];c0=[x/2 for x in v]
    d=sum(wi*t*t for wi,t in zip(w,p))-4*s-dot(b,vs)
    assert mv(As,[2*x for x in c])==b
    assert 4*dot(c,mv(As,c))+d+4*s==sum(wi*t*t for wi,t in zip(w,p))
    def pack(c,AI,dd):
        return c,AI,dd,max(sum(abs(x) for x in row) for row in AI),norm2(c),dot(c,mv(AI,c))
    prof.append((p, sum(w),pack(c,Asi,d),pack(c0,Ai,raw_d)))
assert len(cache)==128
assert dmin<F(1,100)
if CASE=="zero":assert dmin==0
print('PASS 1094 sign-reduced profiles, all exact shifted matrices SPD; raw distance',float(dmin),flush=True)

def cell(prof,T,mode):
    p,ws,sh,un=prof; c,Ai,d,invnorm,cn2,rad=sh if mode=='shifted' else un
    if T<d:return None
    q=(T-d)/4
    R2=min(q*invnorm,1-cn2+2*hi(q*rad))
    if R2<0:return None
    r=hi(R2);cl,ch=lo(cn2),hi(cn2)
    if ch+r<1 or cl-r>1:return None
    return (p,c,Ai,q,r)

def incompatible(x,y):
    p,c,Ai,q,r=x;pp,d,Bi,qq,ss=y
    err=hi(q*dot(d,mv(Ai,d)))+hi(qq*dot(c,mv(Bi,c)))+r*ss
    if abs(dot(c,d))-err>F(1,2):return True
    return min(hi(norm2(vecsub(c,d))),hi(norm2(vecadd(c,d))))+r+ss<1

def independent(C,cap=17):
    n=len(C); masks=[sum(1<<j for j in range(n) if C[i][j] or i==j) for i in range(n)]
    @lru_cache(None)
    def f(m):
        if not m:return 0
        i=max((i for i in range(n) if m>>i&1),key=lambda i:(m&masks[i]).bit_count())
        return min(cap,max(f(m&~(1<<i)),1+f(m&~masks[i])))
    return f((1<<n)-1)

def audit_independent(C,cap=17):
    for k in range(min(cap,len(C)),-1,-1):
        for ss in combinations(range(len(C)),k):
            if all(not C[i][j] for i,j in combinations(ss,2)):return k
    raise AssertionError('unreachable')

def layers(mode):
    budget=F(0); countbudget=F(0); last=F(0); rows=[]; certified={}
    for k in range(1,NLEV+1):
        ell=F(k,DEN); base=hi(F(448,3)*ell); cells=[]
        for item in prof:
            T=(base+2*EPS*hi(item[1]))**2
            x=cell(item,T,mode)
            if x is None:continue
            if mode=='shifted':
                y=cell(item,T,'unshifted')
                if y is None:continue
                if y[-1]<x[-1]:x=y
            cells.append(x)
        n=len(cells); C=[[incompatible(x,y) for y in cells] for x in cells];assert C==tr(C) if C else True
        selfok=all(C[i][i] for i in range(n))
        if selfok and n<=30:
            K=independent(C)
            if n<=20:assert K==audit_independent(C)
            N=min(17,n)
            certified[k]=cells
        else:K=N=17
        budget+=(ell-last)*(17-K);countbudget+=(ell-last)*(17-N);last=ell
        rows.append({'k':k,'ell':str(ell),'n':n,'K':K,'N':N,'self':selfok,'patterns':[list(x[0]) for x in cells],'conflicts':[[i,j] for i in range(n) for j in range(i+1,n) if C[i][j]]})
        print(mode,k,n,K,N,selfok,flush=True)
    return budget,countbudget,rows,certified
budget,countbudget,rows,certified=layers('shifted')
oldbudget,oldcount,oldrows,_=layers('unshifted')

# Joint discrete layer optimization: choose a bin for each mode, or skip.
# Each line below ell_K has one such mode; outer cell has capacity one.
# All capacities for levels <= K and all cross-level pair conflict tests are retained.
Kmax=0
while Kmax+1 in certified:Kmax+=1
outer=certified[Kmax]; groups=[]
for x in outer:
    p=x[0];groups.append([(k,y) for k in range(1,Kmax+1) for y in certified[k] if y[0]==p])
# Missing modes at some levels cannot be assigned to those bins.
# Some earlier possible cells might be absent in outer overestimate because of interval
# refinements; then they cannot contain an actual line below ell_K.
# State vertices are pairwise incompatible if a certified cross-bin test fails.
# Precompute all edges to avoid repeat rational evaluation.
for g in groups:assert g
state=[];groupids=[]
for g in groups:
    groupids.append(list(range(len(state),len(state)+len(g))));state.extend(g)
conf=[0]*len(state)
for i,(k,x) in enumerate(state):
    for j,(l,y) in enumerate(state[:i]):
        if x[0]==y[0] or incompatible(x,y):conf[i]|=1<<j;conf[j]|=1<<i
# Reward is the maximum reduction from baseline ell_K per line, in grid units.
reward=[Kmax-k+1 for k,x in state];caps=[rows[k-1]['K'] for k in range(1,Kmax+1)]
order=sorted(range(len(groups)),key=lambda i:len(groupids[i]))
best=0;visits=0;best_states=[]
def joint_rec(idx,chosen,blocked,counts,score):
    global best,visits,best_states
    visits+=1
    if idx==len(order):
        if score>best:best=score;best_states=chosen[:]
        return
    upper=score+sum(max([reward[j] for j in groupids[i] if not blocked>>j&1]+[0]) for i in order[idx:])
    if upper<=best:return
    group=groupids[order[idx]]
    for j in group:
        if blocked>>j&1:continue
        k=state[j][0]
        if any(counts[l]>=caps[l] for l in range(k-1,Kmax)):continue
        newcounts=[v+(l>=k-1) for l,v in enumerate(counts)]
        joint_rec(idx+1,chosen+[j],blocked|conf[j],newcounts,score+reward[j])
    joint_rec(idx+1,chosen,blocked,counts,score)
joint_rec(0,[],0,[0]*Kmax,0)
assert best<=sum(caps)
joint_budget=F(17*Kmax-best,DEN)
print('joint',Kmax,len(groups),len(state),best,'independent levels',sum(caps),'joint budget',joint_budget,'visits',visits,flush=True)
# Combine the joint bound for prefix with independently valid later layer bounds.
joint_total=joint_budget+sum(F(17-row['K'],DEN) for row in rows[Kmax:])
assert joint_total>=budget
# Order statistic lower endpoints. Each actual sorted loss L_i exceeds every threshold
# at which fewer than i lines can be below threshold.
loss_floor=[max([F(row['k'],DEN) for row in rows if row['K']<i]+[F(0)]) for i in range(1,18)]
assert sum(loss_floor)>=budget
hp=[[4*t**3-t/2 if i!=j else F(0) for j,t in enumerate(row)] for i,row in enumerate(G)]
b=matmul([[aj*t for aj,t in zip(a,row)] for row in hp],Z)
rad=[dot(v,z) for v,z in zip(b,Z)]; bperp=[[t-r*x for t,x in zip(v,z)] for v,z,r in zip(b,Z,rad)]
A0=2*sum(aj*hi(norm2(v)) for aj,v in zip(a,bperp))
M=[[max(F(1,2),12*(abs(t)+2*EPS)**2-F(1,2)) if i!=j else F(0) for j,t in enumerate(row)] for i,row in enumerate(G)]
B0=sum(aj*abs(r) for aj,r in zip(a,rad))+sum(a[i]*a[j]*(abs(hp[i][j])+2*M[i][j]) for i in range(7) for j in range(7) if i!=j)
Ecenter=sum(a[i]*a[j]*h(G[i][j]) for i in range(7) for j in range(7)); Emax=Ecenter+A0*EPS+B0*EPS**2
assert Ecenter>F(3,16)
def threshold(L):return F(1,28)+(F(17,28)+L)**2/F(17,7)
def independent_mass_threshold(floors):
    b=[x+F(1,28) for x in floors]
    return F(1,28)+F(4,3)*sum(x*x for x in b)+F(1,3)*sum(b)**2
new_threshold=max(threshold(joint_total),independent_mass_threshold(loss_floor))
assert new_threshold>=threshold(budget)
assert threshold(0)==F(3,16)
print('BUDGET',budget,countbudget,oldbudget,oldcount,'E',float(Ecenter),'Emax',float(Emax),'threshold',float(threshold(budget)),'margin',float(threshold(budget)-Emax),'A,B',float(A0),float(B0),flush=True)
assert threshold(budget)>Emax
assert threshold(oldbudget)<Emax
Eceil=F(-(-Emax.numerator*10**8//Emax.denominator),10**8);assert Eceil>=Emax and threshold(budget)>Eceil
if CASE=='zero':
    # 21 base stereographic coordinates and shared lift parameter vary independently
    # by <= 1e-5: Lipschitz 2 for both stereographic maps.
    assert F(2,10**5)*hi(F(3))+F(2,10**5)<INNER
    assert F(0)<t-F(1,10**5)<t+F(1,10**5)<F(1,4)
result={'status':'PASS','rows':DAT['ps'],'weights':DAT['a'],'eps':str(EPS),'inner_physical_high_energy_radius':str(INNER),'profile_count':len(prof),'min_unshifted_distance_approx':float(dmin),'min_pattern':raw_min_pattern,'center_energy_approx':float(Ecenter),'frame_eigenvalue_lower':str(FLOOR),'hminus_eigenvalue_lower':str(HFLOOR),'D_zero':dmin==0,'gradient_bound':str(A0),'quadratic_bound':str(B0),'energy_upper_exact':str(Emax),'energy_upper_rounded':str(Eceil),'layer_loss_budget':str(budget),'count_loss_budget':str(countbudget),'unshifted_loss_budget':str(oldbudget),'new_threshold':str(threshold(budget)),'independent_line_mass_threshold':str(independent_mass_threshold(loss_floor)),'joint_prefix_levels':Kmax,'joint_mode_groups':len(groups),'joint_states':len(state),'joint_savings_max':best,'joint_separate_savings':sum(caps),'joint_recursion_visits':visits,'joint_state_bins':[k for k,x in state],'joint_state_patterns':[list(x[0]) for k,x in state],'joint_group_ids':groupids,'joint_conflict_masks':conf,'joint_best_states':best_states,'joint_caps':caps,'joint_loss_budget':str(joint_total),'joint_threshold':str(threshold(joint_total)),'combined_threshold':str(new_threshold),'loss_order_floors':[str(x) for x in loss_floor],'old_threshold':str(threshold(oldbudget)),'strict_margin_at_rounded_upper':str(new_threshold-Eceil),'separate_margin_at_rounded_upper':str(threshold(budget)-Eceil),'levels':rows,'unshifted_levels':oldrows}
Path(__file__).with_name('verification_'+CASE+'.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS full-rank, nonplanar region; sphere-constrained shift is essential for this proof',flush=True)
