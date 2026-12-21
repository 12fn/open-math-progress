"""Illustrative SVG only. The proof and checkers do not use this rendering."""
import json, math
from fractions import Fraction
from pathlib import Path
base=Path(__file__).resolve().parent

def zero(f,a,b):
    fa=f(a)
    if not fa*f(b)<0:
        raise ValueError((a,b))
    for _ in range(60):
        m=(a+b)/2
        if fa*f(m)>0:
            a=m
        else:
            b=m
    return (a+b)/2

def branch(lo,hi,lower):
    points=[]
    for i in range(801):
        u=lo+(hi-lo)*math.sin(i*math.pi/1600)**2
        L=u*u-36*u+360
        def K(d):
            return d**3+5928*d*d+(-11856*u*u+206856*u-2190240)*d+24336*u**3
        d=zero(K,0,10*u) if lower else zero(K,10*u,50000)
        x=math.sqrt(max(u*u-d,0))/6
        y=math.sqrt(max(d-L,0))/6
        points.append((x,y))
    return points

def q(u):
    return u**4-150*u**3+4980*u**2-48384*u+73440

left=zero(q,14.,15.)
right=zero(q,26.,27.)
end=zero(q,107.,108.)
start=zero(lambda u:u*u+78*u-1404,15.,16.)
arcs=[branch(left,right,True),branch(start,end,False)]
cert=json.loads((base/'certificate.json').read_text())
cuts=list(map(lambda v:float(Fraction(v)),cert['cuts']))
images=[]
for lo,hi in zip(cuts,cuts[1:]):
    v=zero(lambda t:sum(c*t**i for i,c in enumerate(cert['P'])),lo,hi)
    r=v+78
    u=36*v*(108329*v*v+1232400*v+71791200)/(r*(400*v**3-33129*v*v+2932800*v-2433600))
    images.append((2*v*u/(r*u-1404),323*v/(20*r)))

svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="722" viewBox="0 0 1200 722">',
     '<title>Three critical curves and the seven preimages of (2, 16.15)</title>',
     '<rect width="1200" height="722" fill="#fbfaf7"/>',
     '<g font-family="DejaVu Sans,sans-serif" fill="#172f42">']
def label(x,y,s,sz=15,anchor='start',bold=False):
    svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{sz}" font-weight="{700 if bold else 400}">{s}</text>')
def line(x,y,x1,y1,color,w=1):
    svg.append(f'<path d="M{x} {y}L{x1} {y1}" stroke="{color}" stroke-width="{w}"/>')
def mark(x,y,r):
    svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="#ca4b1d" stroke="#fff" stroke-width="1.2"/>')
label(56,47,'Three critical curves and seven images',30,bold=True)
label(56,79,'Binary plasma lens     /     h = 1     /     unit core     /     source (2, 16.15)',16)
line(818,41,854,41,'#17687a',3)
label(864,46,'Critical curve')
mark(1035,41,6)
label(1051,46,'Image')
line(1019,73,1031,85,'#172f42',2)
line(1031,73,1019,85,'#172f42',2)
label(1041,84,'Lens centre')
for idx,(cx,scale,cy,ticks,title) in enumerate([
    (313,24,398,range(-10,11,5),'Full image plane'),
    (897,64,598,range(-4,5,2),'Detail of the seven images')]):
    l=cx-264
    label(l,119,title,18,bold=True)
    svg.append(f'<clipPath id="p{idx}"><rect x="{l}" y="134" width="528" height="528"/></clipPath>')
    svg.append(f'<rect x="{l}" y="134" width="528" height="528" fill="white" stroke="#c6d2d7"/>')
    for i in ticks:
        line(cx+i*scale,134,cx+i*scale,662,'#bdcbd2' if i==0 else '#e3e9ec')
        label(cx+i*scale,684,str(i),13,'middle')
    for i in (range(-10,11,5) if not idx else range(0,7,2)):
        line(l,cy-i*scale,l+528,cy-i*scale,'#bdcbd2' if i==0 else '#e3e9ec')
        label(l-9,cy-i*scale+5,str(i),13,'end')
    svg.append(f'<g clip-path="url(#p{idx})">')
    if idx==0:
        svg.append('<rect x="214" y="224.0" width="198" height="198" stroke="#8f9fa6" fill="#92b9c1" fill-opacity=".09" stroke-dasharray="5,4"/>')
    for arc in arcs:
        for i in [1,-1]:
            for j in [1,-1]:
                pts=' '.join(f'{cx+i*x*scale:.2f},{cy-j*y*scale:.2f}' for x,y in arc)
                svg.append(f'<polyline points="{pts}" fill="none" stroke="#17687a" stroke-linecap="round" stroke-width="2.4"/>')
    for x in [cx-3*scale,cx+3*scale]:
        for t in [1,-1]:
            line(x-5,cy-5*t,x+5,cy+5*t,'#172f42',2)
    for i,(x,y) in enumerate(images,1):
        px,py=cx+scale*x,cy-scale*y
        mark(px,py,6 if idx else 4.6)
        if idx:
            label(px+12,py+5,str(i),15,bold=True)
    svg.append('</g>')
label(1158,708,'Image numbers follow increasing v = D/u.  Coordinates are angular offsets.',13,'end')
svg.append('</g></svg>')
(base/'figure.svg').write_text('\n'.join(svg)+'\n')
