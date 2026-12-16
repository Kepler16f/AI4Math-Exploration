"""Audit the 170-class ledger and reconstruct the residual bridge words.

Read only index.tsv and the three supplementary ledgers. No external
package. This geometric *index* audit assumes the actual tree replays.
"""
import sys, csv
from pathlib import Path
from itertools import combinations, permutations
from collections import Counter
if not __debug__: raise RuntimeError('Enable assertions.')
R=Path(sys.argv[1] if len(sys.argv)>1 else '.')
def records(file):
    with (R/file).open(newline='') as fd:
        return list(csv.DictReader(fd,delimiter='\t'))
def graph(row):
    code=row['graph6'];p=list(map(int,row['public_to_local']))
    assert code[0]=='H' and len(code)==7 and sorted(p)==list(range(9))
    B=''.join(f'{ord(c)-63:06b}' for c in code[1:])
    assert len(B)==36
    E={tuple(sorted((p[a],p[b]))) for i,(a,b) in enumerate((a,b) for b in range(9) for a in range(b)) if B[i]=='1'}
    assert len(E)==int(row['edges'])
    return E
def has(E,a,b):return tuple(sorted((a,b))) in E
def words(E):
    W=set()
    for a,b in sorted(E):
        S=set(range(9))-{a,b}
        N={v:{u for u in S if has(E,u,v)} for v in S}
        if any(len(n)!=2 for n in N.values()):continue
        options=[]
        for v in sorted(S):
            for u in sorted(N[v]):
                path=[v,u]
                for _ in range(5):
                    x,=N[path[-1]]-{path[-2]}
                    path.append(x)
                assert set(path)==S and path[0] in N[path[-1]]
                for x,y in [(a,b),(b,a)]:
                    assert all(not(has(E,x,z) and has(E,y,z)) for z in S)
                    token=''.join('X' if has(E,x,z) else 'Y' if has(E,y,z) else '-' for z in path)
                    options.append((token,x,y,*path))
        W.add(min(options))
    return W
def check_model(E,cycle,extra=()):
    B={tuple(sorted((i,j)))for i,j in zip(cycle,cycle[1:]+cycle[:1])}
    B.update(tuple(sorted(e))for e in extra)
    assert E==B
rows=records('index.tsv');assert len(rows)==170
lookup={int(r['ID']):r for r in rows};assert sorted(lookup)==list(range(200,370))
open_set={k for k,r in lookup.items()if r['root']=='open'}
assert len(open_set)==26 and [k for k,r in lookup.items()if r['root']=='analytic']==[201]
trees=[r for r in rows if r['root']in ['basic','C5']]
for name,expected in [('tight',{214}),('more',{212,222}),('foxtrotC',{221})]:
    add=records(f'{name}/extra.tsv')
    assert {int(r['ID']) for r in add}==expected
    for row in add:
        i=int(row['ID'])
        assert row['graph6']==lookup[i]['graph6'] and row['root']=='C5'
        open_set.remove(i);trees.append(row)
assert len(trees)==147 and sum(int(r['leaves'])for r in trees)==194554
bridges={i:W for i,r in lookup.items()if (W:=words(graph(r)))}
assert len(bridges)==21 and set(bridges)-open_set=={213,264}
assert open_set-set(bridges)=={200,206,265}
check_model(graph(lookup[200]),[0,2,5,1,3,7,6,8,4])
for i,(a,b,c,d,e,x,y,u,v) in [(206,(4,5,8,6,7,0,2,1,3)),(265,(8,6,2,5,3,0,7,1,4))]:
    check_model(graph(lookup[i]),[a,b,c,d,e],[(a,x),(x,y),(y,b),(a,u),(u,v),(v,b)]+([(x,v)]if i==265 else []))
assert len(open_set)==22
print('ID\tgraph6\tword\tX\tY\tcyclic_order')
tokens=set()
for i in sorted(open_set&set(bridges)):
    W=bridges[i]
    assert len({z[0]for z in W})==1
    token,x,y,*path=min(W)
    assert token not in tokens
    tokens.add(token)
    print(i,lookup[i]['graph6'],token,x,y,''.join(map(str,path)),sep='\t')
assert len(tokens)==19
print('PASS: 148 exclusions by ledger; 19 bridge words + C9 + 206 + 265.',file=sys.stderr)
