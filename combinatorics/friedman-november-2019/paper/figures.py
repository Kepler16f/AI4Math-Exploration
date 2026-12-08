from pathlib import Path
from collections import Counter
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
import json
home=Path(__file__).resolve().parent
specs=[
 ('(a) L tetromino, {4,5}', home/'data/L4-45.json', {4:18,5:18}),
 ('(b) L tetromino, {4,6}', home/'data/L4-46.json', {4:38,6:38}),
 ('(c) L pentomino, {4,5}', home/'data/L5-45.json', {4:28,5:28}),
 ('(d) P pentomino, {3,5}', home/'data/P5-35.json', {3:18,5:18})]
color={3:'#e1af6d',4:'#9cc7e3',5:'#8fc9ac',6:'#c6b3de'}
output=Path(__file__).parent/'figures'
output.mkdir(exist_ok=True)
c=canvas.Canvas(str(output/'minimum-tilings.pdf'),pagesize=(490,375))
c.setTitle('Four minimum balanced tilings')
for i,(label,path,expected) in enumerate(specs):
 d=json.loads(path.read_text());W,H=d['width'],d['height'];tiles=d['tiles']
 owner={z:i for i,T in enumerate(tiles) for z in map(tuple,T)}
 assert set(owner)=={(x,y) for x in range(W) for y in range(H)}
 assert sum(len(T) for T in tiles)==len(owner)
 ng=[set() for _ in tiles]
 for (x,y),k in owner.items():
  for z in ((x+1,y),(x,y+1)):
   j=owner.get(z,k)
   if j!=k:ng[k].add(j);ng[j].add(k)
 deg=list(map(len,ng));assert Counter(deg)==expected
 col=i%2;row=i//2
 vx=col*245; ytop=366-row*183
 c.setFont('Helvetica-Bold',12);c.setFillColor(HexColor('#203043'))
 c.drawString(vx+10,ytop,label)
 c.setFont('Helvetica',9)
 c.drawString(vx+10,ytop-15,f'{W} x {H} cells; '+', '.join(f'{n} of degree {a}' for a,n in sorted(expected.items())))
 u=min(220/W,140/H);x0=vx+10+(220-u*W)/2;y0=ytop-24-u*H
 for (x,y),k in owner.items():
  c.setFillColor(HexColor(color[deg[k]]));c.rect(x0+x*u,y0+(H-1-y)*u,u+0.05,u+0.05,0,1)
 edges=set()
 for (x,y),k in owner.items():
  for a,b,q,s in [(-1,0,(0,0),(0,1)),(1,0,(1,0),(1,1)),(0,-1,(0,1),(1,1)),(0,1,(0,0),(1,0))]:
   if owner.get((x+a,y+b))!=k:
    p=(x+q[0],H-1-y+q[1]);t=(x+s[0],H-1-y+s[1]);edges.add(tuple(sorted((p,t))))
 c.setStrokeColor(HexColor('#233344'));c.setLineWidth(.75)
 for (x,y),(a,b) in edges:c.line(x0+x*u,y0+y*u,x0+a*u,y0+b*u)
c.showPage();c.save()
