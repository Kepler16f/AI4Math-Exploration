#!/usr/bin/env python3
"""Enumerate triangle-free graphs by one-vertex extensions and exact isomorphism.
This is an independent census; it makes no geometric exclusion claim.
"""
import collections,itertools,json,networkx as nx
from pathlib import Path

def independents(g):
    adj=[sum(1<<v for v in g[i]) for i in range(len(g))]
    unions=[0]*(1<<len(g));ind=[True]*(1<<len(g))
    for s in range(1,1<<len(g)):
        b=s&-s;i=b.bit_length()-1;r=s^b
        ind[s]=ind[r] and not(adj[i]&r)
        unions[s]=unions[r]|adj[i]
        if ind[s]:yield s,unions[s]

def expand(g):
    return all(n.bit_count()>s.bit_count() for s,n in independents(g))

def add(g,s):
    h=g.copy(); n=len(g);h.add_node(n);h.add_edges_from((i,n) for i in range(n) if s>>i&1);return h

def key(g):
    # This is merely a bucket key: every deletion uses exact isomorphism.
    return tuple(sorted(dict(g.degree()).values())), nx.weisfeiler_lehman_graph_hash(g,iterations=3)

def generate(n):
    gs=[nx.empty_graph(0)]
    for k in range(n):
        buckets=collections.defaultdict(list)
        for g in gs:
            for s in itertools.chain([0],(s for s,_ in independents(g))):
                h=add(g,s);b=buckets[key(h)]
                if not any(nx.is_isomorphic(h,x) for x in b): b.append(h)
        gs=[g for b in buckets.values() for g in b]
        print(k+1,len(gs),flush=True)
    return gs

if __name__=='__main__':
    gs=generate(9)
    print('triangle-free order-9:',len(gs))
    candidates=[g for g in gs if expand(g)]
    counts=collections.Counter(g.number_of_edges() for g in candidates)
    print('strict independent expansion:',len(candidates),sorted(counts.items()))
    rows=[dict(graph6=nx.to_graph6_bytes(g,header=False).decode().strip(),edges=sorted([list(sorted(e)) for e in g.edges()]),size=g.number_of_edges(),degree=sorted(dict(g.degree()).values()),alpha=max(s.bit_count() for s,_ in independents(g))) for g in candidates]
    rows.sort(key=lambda r:(r['size'],r['graph6']))
    Path(__file__).with_name('strict_expansion_order9.json').write_text(json.dumps({'triangle_free_count':len(gs),'strict_expansion_count':len(candidates),'counts_by_edges':dict(sorted(counts.items())),'graphs':rows},indent=2)+'\n')
