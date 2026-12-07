
from itertools import combinations
import json,sys
D={(1,0),(-1,0),(0,1),(0,-1)}
def read(s):return tuple((i,j) for j,r in enumerate(s.split('/')) for i,z in enumerate(r) if z=='#')
def orbit(sh):
 a=[]
 for v in [sh,[(y,x) for x,y in sh]]:
  for s,t in [(1,1),(1,-1),(-1,1),(-1,-1)]:
   w=[(s*x,t*y) for x,y in v];a.append(tuple(sorted((x-min(z[0] for z in w),y-min(z[1] for z in w)) for x,y in w)))
 return min(a)
def conn(w):
 C=set(w);seen=set();todo=[next(iter(C))]
 while todo:
  x,y=todo.pop()
  if (x,y) in seen:continue
  seen.add((x,y))
  todo += [(x+u,y+v) for u,v in D if (x+u,y+v) in C and (x+u,y+v) not in seen]
 return len(seen)==len(C)
def verify(S,F):
 target=orbit(read(S));frame=read(F)
 assert conn(read(S)) and conn(frame) and len(read(S))==6 and 15<=len(frame)<=19
 classify={}
 for t in range(1,len(frame)//2+1):
  for P in combinations(range(len(frame)),t):
   w=tuple(frame[i] for i in P)
   if conn(w):classify.setdefault(orbit(w),[]).append(sum(1<<i for i in P))
 def acnt(l):
  for i,j in combinations(l,2):
   if i&j:continue
   break
  else:return 1
  for i,j in combinations(l,2):
   if i&j:continue
   for k in l:
    if (i|j)&k==0:return 3
  return 2
 k2=[x for x,L in classify.items() if acnt(L)==2]
 assert k2==[target],k2
 pair=next((i,j) for i,j in combinations(classify[target],2) if i&j==0)
 P=[tuple(frame[i] for i in range(len(frame)) if m>>i&1) for m in pair]
 return dict(target=S,frame=F,n=len(frame),shape_classes=len(classify),P=P)
rows=json.loads(sys.stdin.read())
for x in rows:print(json.dumps(verify(*x)))


