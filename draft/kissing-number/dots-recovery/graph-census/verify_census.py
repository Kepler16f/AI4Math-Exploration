#!/usr/bin/env python3
"""Reproduce the two candidate lists and check exact graph isomorphism classes."""
import collections,hashlib,pathlib,networkx as nx
from census import generate,expand
root=pathlib.Path(__file__).resolve().parent
expected={7:{7:1,8:2,9:2,10:1},9:{9:1,10:5,11:21,12:43,13:49,14:31,15:14,16:4,17:2}}
for n in (7,9):
    a=[g for g in generate(n) if expand(g)]
    rows=[line.split() for line in (root/f'candidates-order{n}.tsv').read_text().splitlines()]
    b=[nx.from_graph6_bytes(code.encode()) for _,code in rows]
    assert collections.Counter(g.number_of_edges() for g in a)==expected[n]
    assert len(a)==len(b)
    assert all(g.number_of_nodes()==n and sum(nx.triangles(g).values())==0 and expand(g) and g.number_of_edges()==int(row[0]) for g,row in zip(b,rows))
    # Match all classes bijectively; graph6 strings need not be canonical.
    unused=list(b)
    for g in a:
        matches=[i for i,h in enumerate(unused) if nx.is_isomorphic(g,h)]
        assert len(matches)==1
        unused.pop(matches[0])
    assert not unused
    print('PASS order',n,'classes',len(a),'sha256',hashlib.sha256((root/f'candidates-order{n}.tsv').read_bytes()).hexdigest())
