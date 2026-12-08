#!/usr/bin/env python3
"""Convert the independently selected exact rival placements into Lean data."""
from pathlib import Path
import sys

def geometry(s):
    pts=tuple(tuple(map(int,p.split(','))) for p in s.split(';') if p)
    assert tuple(sorted(set(pts))) == pts
    return pts

def tuples(pts):return '['+', '.join(f'({x},{y})' for x,y in pts)+']'
def lean_row(f,a,b):return '  ⟨'+', '.join('fromPoints '+tuples(q) for q in (f,a,b))+f', ({a[0][0]},{a[0][1]})⟩'
records=[]
for line in Path(sys.argv[1]).read_text().splitlines():
    if not line.startswith('TIE F '):
        continue
    _, _, rawf, _, rawr, _, rawa, _, rawb = line.split()
    f,r,a,b = map(geometry, (rawf,rawr,rawa,rawb))
    assert len(f)==19 and len(a)==len(b)==len(r)
    assert set(a).isdisjoint(b) and set(a+b)<=set(f)
    records.append((f,a,b))
assert len(records)==len({r[0] for r in records})==77
print('def certifiedLeaves : List Leaf := [')
print(',\n'.join(lean_row(*r) for r in sorted(records)))
print(']')
