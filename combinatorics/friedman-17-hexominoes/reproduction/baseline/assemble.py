from pathlib import Path
import json
from verify import cells, info
from path_search import free_shape

D=Path('search')
def read(name):
    return json.loads((D/name).read_text())
def js(name):
    for r in (D/name).read_text().splitlines():
        try: yield json.loads(r)
        except json.JSONDecodeError: pass
def canon(v):
    return free_shape(cells(v) if isinstance(v,str) else v)
def pict(v):
    W=max(x for x,y in v)+1;H=max(y for x,y in v)+1; v=set(v)
    return '/'.join(''.join('#' if (x,y) in v else '.' for x in range(W)) for y in range(H))
best={}
def push(t,f,ct,area,source):
    q=canon(t); z=canon(f)
    if len(z)!=area or len(q)!=6: raise ValueError('inconsistent input')
    if q in best and best[q]['area']<=area: return
    best[q]=dict(target=q,frame=z,count=ct,area=area,source=source)
lb={}
for r in read('exact_through_17.json'):
    q=canon(r['target'])
    lb[q]=r['minimum'] or 18
    if r['minimum']:
        push(r['target'],r['frame'],2,r['minimum'],'independent triple deletion search')
for r in read('heuristic_witnesses.json')['witnesses']:
    push(r['target'],r['frame'],r['copies'],r['area'],'seeded witness search')
# Independently recorded targeted runs; only list negatives from exhaustive runs.
if (D/'targeted.json').exists():
    for r in read('targeted.json'):
        q=canon(r['target'])
        lb[q]=max(lb[q],r['lower'])
        if r.get('frame') is not None:
            push(r['target'],r['frame'],r['count'],r['area'],'focused exact search')
univ={canon(r['target']):r for r in map(json.loads,Path('reservoir_witnesses.jsonl').read_text().splitlines())}
rr=json.loads(Path('rectangle_witness.json').read_text()); univ[canon(rr['target'])]=rr
assert set(lb)==set(univ) and len(lb)==35
for q,r in best.items():
    assert r['area']>=lb[q],(q,r,lb[q])
    assert info(r['frame'],q,r['count'])['area']==r['area']
with open('small_witnesses.jsonl','w') as f:
    for r in sorted(best.values(),key=lambda r:(r['area'],r['target'])):
        print(json.dumps(r),file=f)
count=0
with open('table.md','w') as f:
    print('# 六连方的辨识框：35 种',file=f)
    print('\n斜线分隔各行，# 是格子。区间两端分别为已证下界、已核验上界。小框有坐标证书；只给出较大上界时用平面铺法构造。\n',file=f)
    print('| 目标 | 最小面积或区间 | 构造的辨识份数 | 小框示意 |\n|---|---:|---:|---|',file=f)
    for q in sorted(lb,key=lambda q:(lb[q],q)):
        lo=lb[q];r=best.get(q,univ[q]);hi=r['area'];count+=lo==hi
        print(f"| `{pict(q)}` | {hi if lo==hi else f'{lo}–{hi}'} | {r['count']} | "+(f"`{pict(r['frame'])}`" if q in best else ('矩形铺法构造' if 'rect' in r else '周期铺法构造'))+" |",file=f)
print('exact',count,'small',len(best))
for q in sorted(lb):
    if q not in best or best[q]['area']!=lb[q]: print(pict(q),lb[q],best.get(q,univ[q])['area'])
