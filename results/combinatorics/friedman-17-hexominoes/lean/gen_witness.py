#!/usr/bin/env python3
"""Populate Witness.lean with the 35 review-package rows; no certificates
other than actual coordinates are accepted by the Lean checker."""
import argparse,json
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('data',nargs='?',default=Path(__file__).resolve().parents[1]/'paper'/'minima.jsonl')
p.add_argument('--limit',type=int)
p.add_argument('--select',type=int)
a=p.parse_args()
dest=Path(__file__).with_name('Witness.lean')
base=dest.read_text().split('-- BEGIN GENERATED WITNESSES')[0].rsplit('end Friedman17.Witness',1)[0].rstrip()
data=list(map(json.loads,Path(a.data).read_text().splitlines()))
items=list(enumerate(data))
if a.select is not None:items=items[a.select:a.select+1]
if a.limit is not None:items=items[:a.limit]
def nm(i): return f'witness{i:02}'
def pts(s): return '['+', '.join(f'({u},{v})' for u,v in s)+']'
lines=['-- BEGIN GENERATED WITNESSES',
       'structure Record where','  target : Shape','  frame : Shape','  count : ℕ','  area : ℕ','',
       'def Verified (w : Record) : Prop := w.frame.card = w.area ∧ Distinguishing w.frame w.target w.count',
       '', 'def fromPoints (L : List Point) : Shape := L.toFinset','',
       '/- The only native-decide calls below evaluate the proved-sound finite checker on',
       '   explicit coordinate data; the mathematical checker and the soundness',
       '   theorem are checked by the Lean kernel without native proof shortcuts. -/','']
for i,w in items:
    lines.extend([f'def {nm(i)} : Record :=',
        f"  ⟨fromPoints {pts(w['target'])}, fromPoints {pts(w['frame'])}, {w['count']}, {w['minimum']}⟩",
        f'theorem {nm(i)}_verified : Verified {nm(i)} := by',
        f"  change ({nm(i)}.frame.card = {w['minimum']}) ∧",
        f'    Distinguishing {nm(i)}.frame {nm(i)}.target {nm(i)}.count',
        '  exact ⟨by decide, check_sound (by native_decide)⟩',''])
lines.extend(['def records : List Record := ['+', '.join(nm(i) for i,_ in items)+']','',
              f'theorem records_length : records.length = {len(items)} := rfl','',
              'theorem all_records_verified : ∀ w ∈ records, Verified w := by',
              '  intro w h',
              '  simp only [records, List.mem_cons, List.not_mem_nil, or_false] at h'])
if len(items)>1:
    lines.append('  rcases h with '+' | '.join('h' for _ in items))
    lines.extend([f'  · subst w; exact {nm(i)}_verified' for i,_ in items])
elif items: lines.extend(['  subst w', f'  exact {nm(items[0][0])}_verified'])
else:lines.extend(['  exact False.elim h'])
lines.extend(['','end Friedman17.Witness',''])
dest.write_text(base+'\n\n'+'\n'.join(lines))
