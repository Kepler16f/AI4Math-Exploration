#!/usr/bin/env python3
"""Independent final witnesses and bounded-exhaustion certificate for C."""
from pathlib import Path
import json, re, subprocess
from f17_number_verify import verify, canon, pts
P=Path(__file__).resolve().parent
binary=P/'f17_number_exact'
old19=P/'f17_number_exact_19_ids12_11.txt'
oldstats=P/'f17_number_exact_19_ids12_11_stats.log'
target=canon([(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)])
donor=canon([(0,0),(0,1),(1,1),(1,2),(2,2)])
def parse(text,stats,n):
    fam={int(q):int(c) for q,c in re.findall(r'^FAMILY (\d+) (\d+)$',stats,re.M)}
    m=re.search(r'^RESULT 12 (\d+) (\d+) (\d+) (\d+)$',stats,re.M)
    q,t,e,k=map(int,m.groups())
    assert t<=fam[q] and e<=t and k<=e
    witnesses=[]
    for tline in text.splitlines():
        raw=re.fullmatch(r'FOUND 12 (\d+) (\d+) TARGET (\S+) FRAME (\S+)',tline)
        if raw is None:continue
        a,b=map(int,raw.group(1,2))
        assert a==n and b==2
        shape=canon(pts(raw[3])); assert shape==target
        frame=pts(raw[4]); assert len(frame)==n
        target_packing,counts=verify(shape,frame,2)
        witnesses.append({'frame':frame,'target_packing':target_packing,
                          'counts_by_size':counts})
    assert len(witnesses)==k,(n,len(witnesses),k)
    assert len({canon(w['frame']) for w in witnesses})==k
    return {'area':n,'donor_family':fam[q],'exact_two_target':t,
            'all_mandatory_pentomino_packs':e,'witness_count':k,'witnesses':witnesses}
out=[]
for n in (15,16,17):
    r=subprocess.run([str(binary),str(n),'12'],check=True,text=True,capture_output=True)
    (P/f'f17v2_number_staircase_{n}.log').write_text(r.stderr)
    out.append(parse(r.stdout,r.stderr,n))
r18=P/'f17_number_exact_18_ids11_12_stats.log'
r18stdout=P/'f17_number_exact_18_ids11_12.txt'
out.append(parse(r18stdout.read_text(),r18.read_text(),18))
out.append(parse(old19.read_text(),oldstats.read_text(),19))
assert [row['witness_count'] for row in out]==[0,0,0,0,4]
meta={
    'target':target,
    'name':'staircase-triangle hexomino',
    'area_min':19,
    'distinguishing_count':2,
    'mandatory_donor':donor,
    'geometry':'Free polyominoes; translations, 90-degree rotations and reflection; shared grid edges for connectivity.',
    'method':'For areas 15..19 a witness has exactly two copies: count one ties the frame, and count >=3 forces area >=20 by the connected pentomino deletion requirement. The mandatory donor W must pack at least three times. Every resulting edge-connected frame has a connected contact graph after grouping three disjoint W copies and the remaining single cells. Build all these unions by adding edge-adjacent non-overlapping units, canonicalizing the partial union under translations and D4 then deduplicating each stage. Test all free shape classes with size <= floor(area/2). Independently verify every witness by enumerating connected subsets of the frame and solving exact disjoint placement packing.',
    'reproduction':{
        'enumerator_source':'f17_number_exact.cpp',
        'compile':'g++ -O3 -std=c++20 f17_number_exact.cpp -o f17_number_exact',
        'run': ['./f17_number_exact %d 12'%n for n in range(15,20)],
        'independent_verifier':'f17_number_verify.py',
        'witness_summary_script':'f17v2_number_staircase_cert.py'
    },
    'counts_by_size_legend':['tile_area','number_of_contained_free_shapes','pack_at_least_2','pack_equal_2'],
    'results':out
}
(P/'f17v2_number_staircase_exact.json').write_text(json.dumps(meta,indent=2)+'\n')
for a in out:
    print(a['area'], a['donor_family'],a['exact_two_target'],a['all_mandatory_pentomino_packs'],a['witness_count'])
