#!/usr/bin/env python3
"""Build the unified exact table from the baseline and follow-up coordinate witnesses."""
from pathlib import Path
from collections import Counter
from verify import info,cells
from path_search import free_shape
import json

def load(p):return [json.loads(s) for s in Path(p).read_text().splitlines() if s.strip()]
def canon(v):return free_shape(cells(v) if isinstance(v,str) else v)
def pict(v):
    v=set(map(tuple,v)); xmin=min(x for x,y in v); xmax=max(x for x,y in v)
    ymin=min(y for x,y in v); ymax=max(y for x,y in v)
    return '/'.join(''.join('#' if (x,y) in v else '.' for x in range(xmin,xmax+1)) for y in range(ymin,ymax+1))
base={canon(r['target']):r for r in load('baseline/small_witnesses.jsonl')}
proof={}
for r in json.loads(Path('baseline/search/exact_through_17.json').read_text()):
    if r['minimum'] is not None:
        q=canon(r['target']); assert base[q]['area']==r['minimum']
        w=base[q].copy();w['evidence']='baseline exact through area 17';proof[q]=w
q=canon('####/##..'); w=base[q].copy();assert w['area']==18;w['evidence']='baseline focus search: exact area 18';proof[q]=w
new={}
for f in ('verified_A_B_C.jsonl','verified_D20.jsonl','verified_E22.jsonl'):
    for r in load('followup/'+f):
        q=canon(r['target'])
        if q not in new:new[q]=r
labels={'A':'##./###/#..','B':'###/###','C':'###/##./#..','D':'##./##./.##','E':'##./###/.#.'}
expected={'A':(19,2),'B':(19,2),'C':(19,2),'D':(20,2),'E':(22,3)}
assert set(new)=={canon(v) for v in labels.values()}
for a,v in labels.items():
    q=canon(v);r=new[q];assert (r['area'],r['count'])==expected[a]
    proof[q]=dict(r,followup_label=a,evidence='followup exact exclusions + independent coordinate verification')
assert len(proof)==35
order=sorted(proof.values(),key=lambda r:(r['area'],canon(r['target'])))
h=Counter()
with open('minima.jsonl','w') as f:
    for r in order:
        evidence=info(r['frame'],r['target'],r['count'])
        assert evidence['area']==r['area']
        h[r['area']]+=1
        print(json.dumps({**r,**evidence,'minimum':r['area']}),file=f)
assert dict(h)=={15:5,16:16,17:8,18:1,19:3,20:1,22:1}
tab=('| 目标 | 最小面积 | 辨识份数 | 最小框见证 |\n'
     '|---|---:|---:|---|')
with open('table.md','w') as f:
    print('# 35 种六连方的精确最小辨识框\n\n每个形状以斜线分行；井号代表占据格。上下界分别由穷举和坐标见证证明。框允许有孔。\n',file=f)
    print(tab,file=f)
    for r in order:
        print(f"| `{pict(r['target'])}` | {r['area']} | {r['count']} | `{pict(r['frame'])}` |",file=f)
with open('followup/five.md','w') as f:
    print('# 最后五种\n\n'+tab,file=f)
    for a,v in labels.items():
        r=proof[canon(v)]
        print(f"| {a} `{pict(r['target'])}` | {r['area']} | {r['count']} | `{pict(r['frame'])}` |",file=f)
print('All 35 exact minima:',dict(h))
