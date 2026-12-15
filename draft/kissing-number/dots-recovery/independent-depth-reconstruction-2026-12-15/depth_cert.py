#!/usr/bin/env python3
"""Exact depth-domain certificates for every archived order-7/order-9 graph.
Generate integer probability witnesses; all pass/fail tests are exact.
No claim about graphs outside the specified depth domains.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json, sys

HERE=Path(__file__).resolve().parent
K=1000
DEN=4*K**4
DIAG=3*K**4
W=10000

def decode(g):
    n=ord(g[0])-63
    assert n in (7,9) and len(g)==1+(n*(n-1)//2+5)//6
    E=[];k=0
    for j in range(1,n):
        for i in range(j):
            if (ord(g[1+k//6])-63)>>(5-k%6)&1:E.append((i,j))
            k+=1
    return n,E

def kernel(k):
    return 4*k**4-K*K*k*k

def matrix(n,E,k,exception):
    A=[[DIAG if i==j else 0 for j in range(n)] for i in range(n)]
    for e in E:
        i,j=e;A[i][j]=A[j][i]=kernel(K if e==exception else k)
    return A

def score(A,w):
    return sum(wi*wj*A[i][j] for i,wi in enumerate(w) for j,wj in enumerate(w))

def witness(n,E,k,exception):
    A=matrix(n,E,k,exception);w=[W//n+(i<W%n) for i in range(n)]
    g=[sum(x*y for x,y in zip(row,w)) for row in A]
    # Integer mass-transfer descent. Each accepted move strictly reduces
    # the displayed quadratic. The proof only trusts the final weighting.
    for _ in range(180):
        a=min(range(n),key=lambda i:g[i]);b=max((i for i in range(n) if w[i]),key=lambda i:g[i])
        d=g[b]-g[a];den=A[a][a]+A[b][b]-2*A[a][b]
        if d<=0 or den<=0:break
        t=min(w[b],(2*d+den)//(2*den))
        if t<=0 or 2*d<=den*t:break
        w[a]+=t;w[b]-=t
        for i in range(n):g[i]+=t*(A[i][a]-A[i][b])
    return w

def threshold(n,E,exception):
    cnum,cden=5289,(27116 if n==7 else 34168)
    def good(k):
        w=witness(n,E,k,exception);v=score(matrix(n,E,k,exception),w)
        return v*cden<=cnum*DEN*W*W,w
    lo,hi=500,1000
    if not good(lo)[0]:return None
    while lo<hi:
        m=(lo+hi+1)//2
        if good(m)[0]:lo=m
        else:hi=m-1
    w=good(lo)[1]
    assert good(lo)[0]
    return {'k':lo,'w':w}

def graph_conditions(n,E):
    e=set(E);A=[sum(1<<j for j in range(n) if tuple(sorted((i,j))) in e) for i in range(n)]
    independent=[]
    for m in range(1,1<<n):
        I=[i for i in range(n) if m>>i&1]
        if any(A[i]&m for i in I):continue
        union=0
        for i in I:union|=A[i]
        assert union.bit_count()>len(I)
        independent.append(I)
    assert all(not ({(i,j),(i,k),(j,k)}<=e) for i,j,k in combinations(range(n),3))
    assert max(map(len,independent))==(3 if n==7 else 4)
    protected=[]
    for i,j in combinations(range(n),2):
        witnesses=[I for I in independent if len(I)==(2 if n==7 else 3) and all(v not in (i,j) and not (A[i]>>v&1) and not (A[j]>>v&1) for v in I)]
        if witnesses:
            assert (i,j) in e # otherwise there would be an independent set of size 5/4.
            protected.append({'edge':[i,j],'anchors':witnesses[0]})
    return protected

def generate(census):
    out=[]
    for n in (7,9):
        rows=(census/f'candidates-order{n}.tsv').read_text().splitlines()
        for row in rows:
            m,g=row.split();nn,E=decode(g);assert nn==n and len(E)==int(m)
            protected=graph_conditions(n,E)
            all_depth=threshold(n,E,None);assert all_depth is not None
            one=[]
            for e in E:
                cert=threshold(n,E,e);assert cert is not None,(g,e)
                one.append({'edge':e,**cert})
            out.append({'n':n,'graph6':g,'edges':len(E),'protected':protected,'all_depth':all_depth,'one_exception':one})
    return out

def validate(out,census):
    # Independent witness evaluation (no descent or search).
    for n in (7,9):
        source=[row.split()[1] for row in (census/f'candidates-order{n}.tsv').read_text().splitlines()]
        assert source==[r['graph6'] for r in out if r['n']==n]
    for r in out:
        n,E=decode(r['graph6']);assert n==r['n'] and len(E)==r['edges']
        assert r['protected']==graph_conditions(n,E)
        assert [tuple(x['edge']) for x in r['one_exception']]==E
        for obj,ex in [(r['all_depth'],None)]+[(x,tuple(x['edge'])) for x in r['one_exception']]:
            k=obj['k'];w=obj['w'];assert 500<=k<=1000 and len(w)==n and all(isinstance(x,int) and x>=0 for x in w) and sum(w)==W
            num=DIAG*sum(x*x for x in w)
            for i,j in E:num+=2*w[i]*w[j]*kernel(K if (i,j)==ex else k)
            assert num*(27116 if n==7 else 34168)<=5289*DEN*W*W,(r['graph6'],ex,k,num)

def summarize(out):
    for n in (7,9):
        rows=[r for r in out if r['n']==n];print('order',n,'graphs',len(rows),'protected deep edges',sum(len(r['protected']) for r in rows),'one-exception witnesses',sum(len(r['one_exception']) for r in rows))
        print('all-depth min/max',min(r['all_depth']['k'] for r in rows),max(r['all_depth']['k'] for r in rows))
        print('one-exception min/max',min(x['k'] for r in rows for x in r['one_exception']),max(x['k'] for r in rows for x in r['one_exception']))
    for r in out:
        if r['n']==7 or r['graph6']=='H?bB@_W':print(r['graph6'],r['edges'],r['all_depth']['k'],min(x['k'] for x in r['one_exception']))

if __name__=='__main__':
    census=Path(sys.argv[1]) if len(sys.argv)>1 else HERE
    path=Path(sys.argv[2]) if len(sys.argv)>2 else HERE/'depth_witnesses.json'
    if path.exists():out=json.loads(path.read_text())
    else:
        out=generate(census);path.write_text(json.dumps(out,separators=(',',':'))+'\n')
    validate(out,census);summarize(out);print('PASS: all stored depth witnesses independently checked')
