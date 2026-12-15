#!/usr/bin/env python3
"""Reconstruct the independent C++ exhaustive-check input from archived JSON."""
import json,sys
from pathlib import Path
case=sys.argv[1]
assert case in ('full','zero')
d=json.loads(Path(__file__).with_name('verification_'+case+'.json').read_text())
bins=d['joint_state_bins']; caps=d['joint_caps']; groups=d['joint_group_ids']; masks=d['joint_conflict_masks']
n=len(bins); K=d['joint_prefix_levels']; assert len(caps)==K and len(masks)==n
assert sorted(j for group in groups for j in group)==list(range(n))
print(n,K,len(groups),d['joint_savings_max'])
print(*bins); print(*caps)
for group in groups: print(len(group),*group)
for i,m in enumerate(masks):
    assert 0<=m<(1<<n) and not (m>>i)&1
    assert all(((m>>j)&1)==((masks[j]>>i)&1) for j in range(n))
    print(*((m>>j)&1 for j in range(n)))
