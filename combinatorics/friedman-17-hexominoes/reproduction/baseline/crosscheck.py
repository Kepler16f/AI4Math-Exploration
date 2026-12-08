"""Compare classification per geometry, not program-specific IDs."""
from pathlib import Path
import json
from path_search import free_shape
from verify import cells
D=Path('search')
read=lambda f:json.loads((D/f).read_text())
def ck(x): return free_shape(cells(x) if isinstance(x,str) else x)
truth={ck(r['target']):r['minimum'] for r in read('exact_through_17.json')}
assert len(truth)==35
for area,file in [(15,'f17_alg_area15.json'),(16,'f17_alg_area16_new.json'),(17,'f17_alg_area17_results.json')]:
    data=read(file)['hexominoes']
    got={ck(r['target']):bool(r['witnessCount']) for r in data}
    assert len(got)==len(data)
    visible={q:t for q,t in truth.items() if t is None or t>=area}
    assert got.keys()==visible.keys()
    for q,yes in got.items():
        assert yes==(visible[q]==area),(area,q,yes,visible[q])
    print('Agreement area',area, 'tested',len(got), 'new exact',sum(got.values()))
