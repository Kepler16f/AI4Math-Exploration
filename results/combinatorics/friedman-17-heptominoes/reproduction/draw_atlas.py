from pathlib import Path
import json
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

here=Path(__file__).resolve().parent
data=json.loads((here/'minima-witnesses.json').read_text())
c=Canvas(str(here.parent/'paper'/'atlas.pdf'),pagesize=(595.28,841.89))
c.setTitle('Minimum distinguishing frames for four heptominoes')
c.setAuthor('Tianze Hu')
def txt(x,y,s,size=10,bold=False,color='#17283a'):
    c.setFillColor(HexColor(color))
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    c.drawString(x,y,s)
def paint(rows,marks,px,py,s):
    for y,row in enumerate(rows):
        for x,v in enumerate(row):
            if v!='#':continue
            c.setFillColor(HexColor(marks.get((x,y),'#e2e8ef')))
            c.setStrokeColor(HexColor('#374d60')); c.setLineWidth(.45)
            c.rect(px+s*x,py-s*(y+1),s,s,fill=1,stroke=1)
txt(38,795,'Four minimum heptomino frames',23,True)
txt(39,772,'Friedman #17  |  All-size rivals; holes allowed in the frame.',10)
txt(39,753,'Each colour marks a disjoint copy. The proofs certify the minima.',10)
for i,(r,lab) in enumerate(zip(data,['Sicherman t7-31','Sicherman t7-86','Sicherman t7-107','Holed heptomino'])):
    x=38+260*(i%2); y=712-287*(i//2)
    c.setStrokeColor(HexColor('#c3cad3')); c.roundRect(x,y-237,240,249,10,stroke=1,fill=0)
    txt(x+12,y-10,lab,14,True)
    txt(x+12,y-28,f'Area {r["area"]} cells; exact packing 2',9)
    txt(x+12,y-51,'Target',9,True)
    paint(r['target'],{},x+12,y-57,10)
    txt(x+12,y-119,'Frame',9,True)
    marks={tuple(v):col for copy,col in zip(r['copies'],['#5ca7d7','#edba60']) for v in copy}
    scale=min(13,104//len(r['frame']))
    paint(r['frame'],marks,x+13,y-126,scale)
txt(39,78,'Tianze Hu  |  Coordinate data and exact verification accompany the manuscript.',9)
c.save()
