"""Generate a vector atlas and a stable 1-based index from minima.jsonl."""
import json
from pathlib import Path
records=[json.loads(s) for s in Path('minima.jsonl').read_text().splitlines()]
assert len(records)==35 and records[29]["minimum"]==18
pal=['copA','copB','copC']
with open('atlas.tex','w') as out:
    def put(*args): print(*args,file=out)
    put(r'\begin{tikzpicture}[x=1pt,y=1pt,line join=round]')
    # 442 by 466 pt, inside the US-letter article text block.
    put(r'\path[use as bounding box] (0,0) rectangle (441,464);')
    put(r'\draw[tileline!35,line width=.3pt] (0,0) rectangle (441,464);')
    for q in range(1,5):
        put(rf'\draw[tileline!30,line width=.3pt] ({88.2*q:.1f},0)--({88.2*q:.1f},464);')
    for q in range(1,7):
        y=464*q/7
        put(rf'\draw[tileline!30,line width=.3pt] (0,{y:.1f})--(441,{y:.1f});')
    for i,r in enumerate(records):
        left=i%5*88.2; bx=left+14; rowtop=464-i//5*(464/7)
        target={tuple(p) for p in r['target']}
        frame={tuple(p) for p in r['frame']}
        mark={tuple(p):pal[k] for k,C in enumerate(r['copies']) for p in C}
        assert len(mark)==6*r['count'] and mark.keys()<=frame
        for is_frame,shape,cx in [(False,target,bx),(True,frame,left+55)]:
            a=min(x for x,y in shape);b=max(x for x,y in shape)
            c=min(y for x,y in shape);d=max(y for x,y in shape)
            step=min(5.0,(56 if is_frame else 23)/(b-a+1),43/(d-c+1))
            for x,y in sorted(shape):
                X=cx+step*(x-(a+b+1)/2)
                Y=rowtop-25+step*((c+d-1)/2-y)
                fill=mark.get((x,y),'rest') if is_frame else 'ink'
                put(rf'\filldraw[fill={fill},draw=tileline,line width=.25pt] ({X:.2f},{Y:.2f}) rectangle ++({step:.2f},{step:.2f});')
        label=r.get('followup_label','')
        index=f'{i+1:02} ({label})' if label else f'{i+1:02}'
        put(rf'\node[font=\scriptsize,text=ink] at ({left+44.1:.1f},{rowtop-57:.2f}) {{\#{index} \quad \textbf{{{r["minimum"]}}} cells}};')
    put(r'\end{tikzpicture}')
