#!/usr/bin/env python3
"""Exhaustive monotone frames independently of the all-connected-frames search."""
import argparse, json
from collections import Counter,defaultdict

def equiv(word):
    inv=word.translate(str.maketrans('01','10'))
    return min(word,word[::-1],inv,inv[::-1])

def points(word):
    x=y=0; ret=[(x,y)]
    for bit in word:
        x+=bit=='0'
        y+=bit=='1'
        ret.append((x,y))
    return ret

def free_shape(cells):
    ret = []
    for swap in (False,True):
        for a in (1,-1):
            for b in (1,-1):
                v=[(a*(y if swap else x),b*(x if swap else y)) for x,y in cells]
                u=min(x for x,y in v); w=min(y for x,y in v)
                ret.append(tuple(sorted((x-u,y-w) for x,y in v)))
    return min(ret)

def histogram(frame,s):
    # An interval starting at i occupies vertices i,...,i+s-1.
    # Greedy earliest finish is optimal for equal-length disjoint intervals.
    last={}; count=Counter()
    for i in range(len(frame)+2-s):
        key=equiv(frame[i:i+s-1])
        if i>=last.get(key,0):
            count[key]+=1
            last[key]=i+s
    return count

def solve(k, lo,hi):
    targets={equiv(format(v,'0%db'%(k-1))) for v in range(1<<(k-1))}
    known={}
    for n in range(lo,hi+1):
        if len(known)==len(targets): break
        hits=Counter()
        for v in range(1<<(n-2)):
            w='0'+format(v,'0%db'%(n-2))
            if w!=equiv(w): continue
            main=histogram(w,k)
            useful=[(p,c) for p,c in main.items() if c>=2 and p not in known and list(main.values()).count(c)==1]
            if not useful: continue
            for s in range(1,n//2+1):
                if s==k: continue
                rivals=set(histogram(w,s).values())
                useful=[(p,c) for p,c in useful if c not in rivals]
                if not useful: break
            for p,c in useful:
                if p not in hits:
                    print(json.dumps({'cells':k,'area':n,'count':c,'target':free_shape(points(p)),'frame':free_shape(points(w)),'target_word':p,'frame_word':w}),flush=True)
                hits[p]+=1
        known.update(hits)
        print('#',k,n,len(known),len(targets),sorted(hits.items()),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('k',type=int)
    p.add_argument('lo',type=int)
    p.add_argument('hi',type=int)
    a=p.parse_args()
    solve(a.k,a.lo,a.hi)
