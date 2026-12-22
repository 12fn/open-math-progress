"""Draw the exact cover and the separate floating-point survey."""
from PIL import Image,ImageDraw,ImageFont
from math import sqrt
import csv
M=2
pic=Image.new('RGB',(1400*M,1170*M),'#fcfbf8')
pen=ImageDraw.Draw(pic)
ink='#142c3e';muted='#486075';teal='#006e76';gold='#efab36';plum='#923d71';blue='#3575ba'
def label(x,y,msg,size=17,color=ink,bold=False,anchor='lm'):
    font=ImageFont.truetype('/usr/share/fonts/truetype/dejavu/DejaVuSans'+('-Bold' if bold else '')+'.ttf',size*M)
    pen.text((x*M,y*M),msg,color,font=font,anchor=anchor)
def rect(x,y,w,h,col):
    pen.rectangle((x*M,y*M,(x+w)*M,(y+h)*M),col)
def line(x,y,x1,y1,color=muted):
    pen.line((x*M,y*M,x1*M,y1*M),color,M)
def dot(x,y):
    pen.ellipse(((x-6)*M,(y-6)*M,(x+6)*M,(y+6)*M),ink,'white',2*M)
def key(x,y,c,msg):
    rect(x,y-6,12,12,c);label(x+20,y,msg,15,muted)
label(47,45,'Where can a test particle stay in stable equilibrium?',34,ink,True)
label(48,91,'At each α, t runs from the large central mass limit (0) to the zero central mass limit (1).',20,muted)
label(48,127,'The vertical scales magnify the edge near t = 0. Area percentages use the original (α, β) coordinates.',17,muted)
line(48,154,1350,154,'#acbcc7')
label(48,190,'Below the base   /   interval proof',23,ink,True)
key(610,190,teal,'Stable');key(736,190,gold,'Undecided');key(895,190,'#e2e8ec','Excluded')
label(1080,190,'●   Proposed example',15,ink)
label(48,625,'All locations   /   numerical search',23,ink,True)
key(610,625,teal,'Below base only');key(804,625,blue,'Other axial hit');key(985,625,plum,'Off-axis hit')
key(1140,625,'#e2e8ec','No hit')
with open('columns.csv') as f: cols=[list(map(int,row)) for row in list(csv.reader(f))[1:]]
with open('survey.csv') as f: rows=[list(map(float,row)) for row in list(csv.reader(f))[1:]]
k=sqrt(3)
for N,X in [(1,104),(0,790)]:
    width=552
    def axes(y,h,l,r,ticks,abscissa=True):
        rect(X,y,width,h,'#e2e8ec')
        for v in ticks:
            z=y+h-h*(v-l)/(r-l)
            line(X,z,X+width,z,'#ffffff')
            label(X-10,z,'%g'%v,15,muted,anchor='rm')
        for a in [0,.4,.8,1.2,1.6]:
            x=X+a/k*width
            line(x,y,x,y+h,'#ffffff')
            if abscissa:label(x,y+h+19,'%g'%a,15,muted,anchor='mm')
        if abscissa:label(X+width,y+h+20,'α',20,ink,True,'mm')
        label(X-66,y,'t',19,ink,True,'mm')
    title='Newtonian' if N else 'Printed'
    label(X,240,title,20,ink,True)
    label(X+width,240,'0.502 – 0.515%' if N else '1.729 – 1.808%',18,teal,True,'rm')
    axes(270,240,0,.03,[0,.01,.02,.03])
    for n,i,s,l,r in cols:
        if N!=n or l>=3e10:continue
        x=X+width*i/2048
        rect(x,510-r*8e-9,width/2048,(r-l)*8e-9,teal if s else gold)
    dot(X+width*.1/k,510-8000*(1.006-sqrt(1.01))/(k-.1-sqrt(1.01)))
    label(X,570,'No possible hits above t = 0.018.' if N else 'A separate small box near t = 0.99 is proved below the base.',15,muted)
    label(X,674,title,20,ink,True)
    label(X+width,674,'About 1.8%' if N else 'About 5.0%',18,muted,True,'rm')
    axes(703,105,.1,1,[.1,.55,1],False)
    axes(829,210,0,.1,[0,.025,.05,.075,.1])
    for n,a,t,mask in rows:
        if n!=N or not mask:continue
        mask=int(mask)
        y=1039-2100*t if t<.1 else 808-105*(t-.1)/.9
        hh=1.75 if t<.1 else 1
        rect(X+width*(a/k-.5/110),y-hh/2,width/110,hh,plum if mask&4 else blue if mask&2 else teal)
    if N:dot(X+width*1.3/k,1039-2100*(1.62-sqrt(2.69))/(k-1.3-sqrt(2.69)))
    else:dot(X+width*.51073612795/k,808-105*((1.22-sqrt(1+.51073612795**2))/(k-.51073612795-sqrt(1+.51073612795**2))-.1)/.9)
label(48,1100,'Lower dots mark additional certified examples. Off-axis hits take color priority, followed by other axial hits.',16,muted)
label(48,1133,'The search can miss roots. The slice α = 1/√3 is excluded throughout. Thin boundaries may be smaller than a pixel.',16,muted)
pic.resize((1400,1170),Image.Resampling.LANCZOS).save('map.png')
