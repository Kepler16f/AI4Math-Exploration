from itertools import combinations
from collections import Counter
import json
from pathlib import Path
from functools import cache
root=Path(__file__).resolve().parents[1]
directions={(1,0),(-1,0),(0,1),(0,-1)}
def normalize(t):
    minx=min(x for x,y in t); miny=min(y for x,y in t)
    return tuple(sorted((x-minx,y-miny) for x,y in t))
def orientations(t):
    return {normalize([(a*x,b*y) for x,y in (tuple((y,x) for x,y in t) if xy else t)]) for xy in [False,True] for a in [1,-1] for b in [1,-1]}
def ckey(t):return min(orientations(t))
def conn(s):
    r=set(s); a=[r.pop()]
    for x,y in a:
        for i,j in directions:
            z=(x+i,y+j)
            if z in r:r.remove(z);a.append(z)
    return not r
def maxthreshold(li,k):
    uniq=sorted(set(li))
    def f(part,n,i):
        if n==0:return True
        return any(not (part & uniq[j]) and f(part|uniq[j],n-1,j+1) for j in range(i,len(uniq)-n+1))
    return f(0,k,0)
def codepts(A,t):
    ss={a:1<<i for i,a in enumerate(A)}
    out=set()
    for s in orientations(t):
        x,y=s[0]
        for p,q in A:
            m=0
            for a,b in s:
                z=ss.get((p+a-x,q+b-y),0)
                if not z:break
                m|=z
            else:out.add(m)
    return out
def verify_row(r):
    A=tuple(map(tuple,r['frame']));t=tuple(map(tuple,r['target']));k=r['count']
    assert len(A)==len(set(A))==r['area']==r['minimum'] and all(isinstance(z,int) for p in A for z in p)
    assert len(t)==len(set(t))==6 and conn(A) and conn(t)
    mark=[set(map(tuple,x)) for x in r['copies']]
    assert len(mark)==k and len(set.union(*mark))==6*k
    assert all(len(x)==6 and x<=set(A) and ckey(tuple(x))==ckey(t) for x in mark)
    adj=[sum(1<<i for i,(u,v) in enumerate(A) if abs(u-x)+abs(v-y)==1) for x,y in A]
    cls={}
    for n in range(1,len(A)//k+1):
        for inds in combinations(range(len(A)),n):
            m=sum(1<<i for i in inds);q=m&-m;seen=q
            while q:
                b=q&-q;q^=b
                z=adj[b.bit_length()-1]&m&~seen
                seen|=z;q|=z
            if seen==m:
                c=ckey(tuple(A[i] for i in inds))
                cls.setdefault(c,[]).append(m)
    ties={x for x,li in cls.items() if maxthreshold(li,k) and not maxthreshold(li,k+1)}
    assert ties=={ckey(t)},(r,ties)
    return ckey(t)
records=[json.loads(s) for s in (root/'reproduction'/'minima.jsonl').read_text().splitlines()]
assert Counter((r['minimum'],r['count']) for r in records)=={(15,2):5,(16,2):16,(17,2):8,(18,2):1,(19,2):3,(20,2):1,(22,3):1}
shapeSet={((0,0),)}
for _ in range(5):
    shapeSet={ckey((*p,(x+u,y+v))) for p in shapeSet for x,y in p for u,v in directions if (x+u,y+v) not in p}
targets={verify_row(r) for r in records}
assert len(records)==len(shapeSet)==len(targets)==35 and shapeSet==targets
print('All 35 witnesses and marked copies, distinct cover, area and counts independently verified.',flush=True)
for rel,n,num in [('reproduction/baseline/search/f17_alg_area20_xbranch_mult3.json',20,2),('audit/E21-triple.json',21,246)]:
    d=json.loads((root/rel).read_text()); t=tuple(map(tuple,d['target']))
    fail=d.get('bad',d.get('bads'))
    assert d['area']==n and len(fail)==num and not d['good']
    assert len({ckey(tuple(map(tuple,r['frame']))) for r in fail})==num
    for r in fail:
        F=tuple(map(tuple,r['frame']));Q=tuple(map(tuple,r['competingShape']))
        assert len(set(F))==len(F)==n and conn(F) and conn(Q) and ckey(Q)!=ckey(t)
        for s in (t,Q):
            places=codepts(F,s)
            assert maxthreshold(places,3) and not maxthreshold(places,4)
    print(n,'each of',num,'recorded ties independently verified.',flush=True)
