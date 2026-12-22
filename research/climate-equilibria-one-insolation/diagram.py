"""Schematic at the certified centers. Run after check_297.py."""
from math import pi,sin
from pathlib import Path
import sys
import subprocess
from html import escape

lines = subprocess.check_output([sys.executable,'-B','check_297.py'],text=True).splitlines()[1:-1]
data = Path('profiles.txt').read_text().splitlines()
c = sin(pi/8)
ink,light,water,soil,ice = '#123041','#4b6475','#0b7084','#cd7937','#def1fc'
x0,width=245,870
s=['<svg xmlns="http://www.w3.org/2000/svg" width="1280" height="1580" viewBox="0 0 1280 1580">',
   '<title>48 certified equilibria at Q = 297 W/m²</title>',
   '<desc>One hemisphere per row. Land at the left, ocean at the right. The other hemisphere is the mirror image.</desc>',
   '<rect width="1280" height="1580" fill="white"/>']
def label(x,y,t,size=15,anchor='start',color=ink,bold=False):
    weight=700 if bold else 400
    s.append(f'<text x="{x}" y="{y}" font-family="DejaVu Sans, sans-serif" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}" fill="{color}">{escape(t)}</text>')
def rect(x,y,w,h,col):
    s.append(f'<rect x="{x:.4f}" y="{y}" width="{w:.4f}" height="{h}" fill="{col}"/>')
label(36,53,'48 ice configurations at Q = 297 W/m²',32,bold=True)
label(36,88,'Each row shows one hemisphere, ordered by equatorial temperature. Reflect across the equator for the whole planet.',18,color=light)
for i,(col,name) in enumerate([(ice,'Ice'),(soil,'Ice-free land'),(water,'Open ocean')]):
    x=36+[0,102,296][i]
    rect(x,117,25,17,col)
    label(x+34,132,name,16)
label(1240,132,'Horizontal scale     x = cos θ',16,'end',light)
for x,title,anchor in [(36,'ID','start'),(216,'Equator °C','end'),(x0,'0   Equator','start'),(x0+c*width,'Coast','middle'),(x0+width,'Pole   1','end'),(1240,'Crossings','end')]:
    label(x,182,title,16,anchor,bold=True)
for i,(line,row) in enumerate(zip(data,lines)):
    _,temp,count,mean=row.split()
    t,*E=map(float,line.split())
    n=len(E)
    z=[0]+E[:-1]+[c]+E[-1:]+[1]
    warm=[(t>-1)^bool(j%2) for j in range(max(n,1))]
    warm+=([False,True] if n==1 else [True,False]) if n else [t>-1]
    y=202+27*i
    label(36,y+15,str(i+1),15,color=light)
    label(216,y+15,f'{t:.6f}',15,'end')
    label(1240,y+15,count,15,'end')
    rect(x0,y,width,20,ice)
    for l,r,a in zip(z,z[1:],warm):
        if a:rect(x0+l*width,y,(r-l)*width,20,soil if r<=c else water)
rect(x0+c*width-.55,195,1.1,1300,ink)
label(36,1526,'Crossings count both hemispheres and exclude the coasts. Equatorial temperatures are rounded estimates.',16,color=light)
label(36,1554,'Samuelsberg–Jakobsen step albedo, symmetric continent. Edge positions use the certified box centers.',16,color=light)
Path('bands.svg').write_text('\n'.join(s+['</svg>']))
