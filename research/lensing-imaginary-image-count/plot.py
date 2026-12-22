"""Data plot for the stack example. Run from this directory."""
import runpy
from PIL import Image,ImageDraw,ImageFont
traces=[]
runpy.run_path('contours.py')['trial']('stack',1,100,traces=traces)
S=2
im=Image.new("RGB",(S*1220,S*840),"white")
d=ImageDraw.Draw(im)
ink="#142e41"
grey="#496574"
teal="#007970"
rust="#bd4b20"
grid="#dbe5eb"
def label(x,y,s,size=18,color=ink,bold=False,anchor="lm"):
    f="/usr/share/fonts/truetype/dejavu/DejaVuSans"+("-Bold" if bold else "")+".ttf"
    d.text((S*x,S*y),s,font=ImageFont.truetype(f,size*S),fill=color,anchor=anchor)
def line(points,c,w=2):
    d.line([(round(x*S),round(y*S)) for x,y in points],fill=c,width=int(S*w),joint="curve")
def dot(pos,c,r=6,bg="white"):
    x,y=pos
    d.ellipse(((x-r)*S,(y-r)*S,(x+r)*S,(y+r)*S),fill=c,outline=bg,width=2*S)
def xy(i,z):
    return (338+570*i+1490*z.real,191-209*z.imag)
label(45,40,"Only two of the four lower saddles reach the real axis",31,ink,True)
label(46,83,"ψ(z) = 4 / [(1 + z²)(4 + z²)]       κ = 1       β = 100       Horizontal scale expanded in both panels",19,grey)
for i,name in enumerate(("Lens plane   z","Value plane   w = g(z)")):
    x0=338+i*570
    label(x0,136,name,22,ink,True,"mm")
    for x in [-.15,-.1,-.05,0,.05,.1,.15]:
        xx=xy(i,x)[0]
        line([(xx,180),(xx,675)],grid,1)
        if x==0 or abs(x)==.1:
            label(xx,697,f"{x:g}",17,grey,False,"mm")
    for y in [0,-.5,-1,-1.5,-2]:
        yy=xy(i,1j*y)[1]
        line([(x0-240,yy),(x0+240,yy)],ink if y==0 else grid,2 if y==0 else 1)
        label(x0-255,yy,f"{y:g}",17,grey,False,"rm")
for z in [-1j,-2j]:
    x,y=xy(0,z)
    for sign in [-1,1]:
        line([(x-6,y-6*sign),(x+6,y+6*sign)],ink,3)
for j in range(0,8,2):
    v=traces[j][0]
    pair=[traces[j][1],traces[j+1][1]]
    color=teal if min(abs(path[-1].imag) for path in pair)<1e-8 else rust
    for path in pair:
        line([xy(0,z) for z in path],color,3)
        if abs(path[-1].imag)<1e-8:
            dot(xy(0,path[-1]),color,7)
    dot(xy(0,pair[0][0]),color,7)
    x,y=xy(1,v)
    line([(x,y),(x,191)],color,3)
    line([(x-6,236),(x,225),(x+6,236)],color,3)
for a,b in [(0,6),(2,4)]:
    pts=[xy(1,traces[j][0]) for j in (a,b)]
    line(pts,ink,3)
    for p in pts:
        dot(p,teal if a==0 else rust,7)
label(49,747,"●  Effective",19,teal,True)
label(220,747,"●  Ineffective",19,rust,True)
label(425,747,"×  Pole",19,ink,True)
label(627,747,"Dark segments connect paired critical values.",18,ink)
label(49,798,"Both orange rays cross the upper segment. Their lifts end near poles when h reaches zero.",20,grey)
im.resize((1220,840),Image.Resampling.LANCZOS).save("stack.png")
