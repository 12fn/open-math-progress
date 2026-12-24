"""Draws figures/example.svg, the best play in the example of README.md. Every number comes from examples.py.
usage: python3 picture.py OUT.svg"""
import sys
if sys.flags.optimize: sys.exit("refuses to run under python -O")
if len(sys.argv)!=2 or sys.argv[1].startswith('-'): sys.exit(__doc__)
from examples import ONE_GOOD as G,RULE
from fractions import Fraction as Q
out=[]; add=out.append
W,H=1030,545
def text(x,y,s,size=15,anchor='start',fill='#222',weight='normal'): add(f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" fill="{fill}" font-weight="{weight}">{s}</text>')
def line(x1,y1,x2,y2,win): add(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{"#1b7f5c" if win else "#b0492f"}" stroke-width="2.5"/>')
def prob(h): return sum(G.joint(RULE,h).values())
def node(h,x,y):
    arm=RULE[h]; P=G.p_good(RULE,h)
    add(f'<rect x="{x}" y="{y}" width="170" height="112" rx="8" fill="#f4f6f8" stroke="#8593a0"/>')
    text(x+85,y+21,f'play machine {arm}',15,'middle','#123a63','bold')
    for j,p in enumerate(P):
        yy=y+32+25*j; add(f'<rect x="{x+34}" y="{yy}" width="{float(p)*92:.2f}" height="17" fill="{"#2f6fad" if j+1==arm else "#b9c4ce"}"/>')
        text(x+22,yy+14,str(j+1),14,'middle'); text(x+38+float(p)*92,yy+14,str(p),14)
def end(h,x,y,win):
    text(x,y,('two wins: ' if win else 'missed: ')+str(prob(h)),15,'start','#1b7f5c' if win else '#b0492f','bold')
def label(x,y,h,r):
    p=prob(h+(r,))/prob(h); text(x,y,('win ' if r else 'loss ')+str(p),14,'middle','#1b7f5c' if r else '#b0492f')
add(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" font-family="Helvetica, Arial, sans-serif" role="img" aria-label="Decision tree of the best play with three machines, three plays and two wins wanted">')
add(f'<rect width="{W}" height="{H}" fill="#ffffff"/>')
for x,s in ((105,'first play'),(385,'second play'),(655,'third play')): text(x,30,s,16,'middle','#555')
Y={():240,(1,):115,(0,):365,(1,0):165,(0,1):315}; X={():20,(1,):300,(0,):300,(1,0):570,(0,1):570}
def go(h,r,x2,y2,lx,ly):
    line(X[h]+170,Y[h]+56,x2,y2,r); label(lx,ly,h,r)
go((),1,300,171,232,212); go((),0,300,421,232,392)
go((1,),1,570,95,525,95); end((1,1),580,100,True)
go((1,),0,570,221,515,222)
go((0,),1,570,371,515,384); go((0,),0,570,497,525,506); end((0,0),580,502,False)
go((1,0),1,840,175,785,184); end((1,0,1),850,180,True); go((1,0),0,840,265,785,267); end((1,0,0),850,270,False)
go((0,1),1,840,325,785,334); end((0,1,1),850,330,True); go((0,1),0,840,415,785,417); end((0,1,0),850,420,False)
for h in X: node(h,X[h],Y[h])
total=sum(prob(h) for h in ((1,1),(1,0,1),(0,1,1))); assert total==G.value(RULE)==Q(9,16)
assert total+sum(prob(h) for h in ((1,0,0),(0,1,0),(0,0)))==1
text(20,540,f'Bars: chance that machine 1, 2 or 3 is the good one. Chance of two wins: {prob((1,1))} + {prob((1,0,1))} + {prob((0,1,1))} = {total}.',15,fill='#333')
add('</svg>')
open(sys.argv[1],'w').write('\n'.join(out)+'\n')
