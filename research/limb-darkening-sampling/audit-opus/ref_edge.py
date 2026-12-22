import sys,math,random,collections,time
sys.path.insert(0,'..');sys.dont_write_bytecode=True
import sing
from mpmath import mp,mpf,atan,sqrt,cbrt
mp.dps=60
na=math.nextafter
S=sing._SPLIT
E=[5e-324,1e-310,1e-300,1e-100,1e-30,2**-53,1e-12,.5,1-1e-9,1-1e-13,1-1e-15,1-2**-52,1-2**-53]
us=E+[S,na(S,0),na(S,1),S+1e-12,S-1e-12,(1+S)/2,na((1+S)/2,1)]
res=collections.Counter();badlist=[]
s=sqrt(18);J=lambda v:9*s*(atan(s*(v-mpf(2)/3))+s*(v-mpf(2)/3)/(1+18*(v-mpf(2)/3)**2)); D=12+J(1)-J(0)
def F(u,w,h):
    u,w,h=map(mpf,(u,w,h));Z=D*u;r=cbrt(w);p=r*sqrt(h)
    if Z<=12:return r+2*Z/3*p-(Z/3-1)*p,-2*Z/3*p,(Z/3-1)*p
    a,b=mpf(0),mpf(1)
    for _ in range(190):
        m=(a+b)/2
        if J(m)-J(0)<D*(1-u):a=m
        else:b=m
    v=(a+b)/2;X=p/(2*((v-mpf(2)/3)**2+mpf(1)/18));y=8*v*X/3
    return r+y-X,-y,X
wa=(0,None)
for u in us:
  for w in E:
    for h in E:
      try:
        c=sing.transform(u,w,h);res['ok']+=1
        if w>1e-300:
            t=F(u,w,h);sc=max(map(abs,t));er=float(max(abs(a-b) for a,b in zip(c,t))/sc)
            if er>wa[0]:wa=(er,(u,w,h))
      except ArithmeticError:res['refused']+=1;badlist.append((u,w,h))
      except Exception as ex:res[type(ex).__name__]+=1;badlist.append((u,w,h,repr(ex)))
print(res,'worst rel err',wa)
c=collections.Counter()
for b in badlist:c['h=%r'%b[2] if b[2]>1-1e-12 else ('w=%r'%b[1])]+=1
print(c)
# refusal rate as function of 1-h , 1-w
rnd=random.Random(3)
for k in range(8,54,3):
    f=g=0
    for _ in range(3000):
        try:sing.transform(rnd.random() or .5,rnd.random() or .5,1-2.0**-k*rnd.uniform(.5,1) if k<53 else 1-2**-53)
        except ArithmeticError:f+=1
        try:sing.transform(rnd.random() or .5,1-2.0**-k*rnd.uniform(.5,1) if k<53 else 1-2**-53,rnd.random() or .5)
        except ArithmeticError:g+=1
    if f or g or k>40:print('2^-%d'%k,'refused h',f/3000,'refused w',g/3000)
n=300000;U=[(rnd.random(),rnd.random(),rnd.random()) for _ in range(n)]
t=time.time();[sing.transform(*x) for x in U];a=time.time()-t
o=sing.physical;sing.physical=lambda *a:True
t=time.time();[sing.transform(*x) for x in U];b=time.time()-t;sing.physical=o
print('us per draw',a/n*1e6,'without rational check',b/n*1e6)
def fl(c2,c3,c4):
    return c3<0 and c2+c3+c4<1 and c2+1.5*c3+2*c4>0 and (8*c4<=-3*c3 or 32*c2*c4>9*c3*c3)
t=time.time();k=0;tr=0;rr=rnd.random
while k<20000:
    tr+=1
    if fl(9*rr(),-16.4853*rr(),10*rr()-1):k+=1
print('pure python rejection us/draw',(time.time()-t)/k*1e6,'trials',tr/k)
import inspect
