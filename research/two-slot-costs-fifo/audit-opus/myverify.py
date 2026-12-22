"""Second, independent check of certificate.json: symbolic in w, no endpoint/tangent shortcut.
For each needed inequality  phi_old(w)-phi_new(w)-D(w) >= 0  on the whole weight range, write the
quadratic exactly and decide its sign on the range (vertex + ends / leading coefficients)."""
import json
from fractions import Fraction as F
from itertools import permutations
d=json.load(open('../checks/certificate.json'))
def add(a,b,s=1): return [x+s*y for x,y in zip(a,b)]
def nonneg(q,l,h):                      # q0+q1 w+q2 w^2 >=0 on [l,h] (h None = infinity)
    ev=lambda w:q[0]+q[1]*w+q[2]*w*w
    if ev(l)<0: return False
    if h is not None:
        if ev(h)<0: return False
    elif q[2]<0 or (q[2]==0 and q[1]<0): return False
    if q[2]>0:
        v=-q[1]/(2*q[2])
        if v>l and (h is None or v<h) and ev(v)<0: return False
    return True
def phi(u,v,l,h):
    u,v=F(u,12),F(v,12)
    if h is None: return [u-l*v,v,F(0)]
    s=(v-u)/(h-l); return [u-l*s,s,F(0)]
FF=(F(3,4),F(3,4)); GG=(F(1),F(2,3)); TWO=(F(2),F(0))
P={'L':(d[0],TWO,F(1),F(5,3)),'B':(d[1],FF,F(5,3),F(3)),'C':(d[2],FF,F(3),None),'T':(d[6],GG,F(3),None),
   'A':(d[3],TWO,F(1),F(5,3)),'D':(d[4],FF,F(5,3),None),'E':(d[5],GG,F(3),None)}
def rb(r,b):   # r(w)*b(w), b in '0','1','w'
    return {'0':[F(0)]*3,'1':[r[0],r[1],F(0)],'w':[F(0),r[0],r[1]]}[b]
poly={'0':[F(0)]*3,'1':[F(1),F(0),F(0)],'w':[F(0),F(1),F(0)]}
for k in 'LBCT':
    rows,r,l,h=P[k]; n=0
    word={'C':(0,1),'T':(0,0,1,0,1)}.get(k)
    for i,(V,*J) in enumerate(rows):
        for a in (0,1):
            if word and word[i%len(word)]!=a: continue
            j=J[a]; assert 0<=j<len(rows)
            if word: assert j%len(word)==(i+1)%len(word)
            for x,y,u,v in rows[j][0]:
                ok=False
                # physical pages 'c','e','m' = online cheap, online dear, missing
                nm='cem'; new=['m','e','c'] if a==0 else ['c','m','e']
                goal=(new[x],new[y])
                for X,Y,U,Z in V:
                    s=(nm[X],nm[Y])
                    mv=[(s,'0')] if 'm' in s else [(('m',s[1]),'1'),((s[0],'m'),'w')]
                    for t,b in mv:
                        if t!=goal: continue
                        D=add(rb(r,b),poly['1w'[a]],-1)
                        if nonneg(add(add(phi(U,Z,l,h),phi(u,v,l,h),-1),D,-1),l,h): ok=True
                assert ok,(k,i,a,x,y); n+=1
    print(k,'ok',n)
for k in 'ADE':
    rows,r,l,h=P[k]; word=(0,0,1,0,1) if k=='E' else (0,1); n=0
    tab=[{(x,y):(u,v) for x,y,u,v in R} for R in rows]
    for i,a in enumerate(word):
        assert len(tab[i])==7
        for off in permutations('pqrst',2):       # online = (p,q)
            for req in 'pqrst':
                on=('p','q'); lab=lambda o,f:tuple(o.index(z) if z in o else 2 for z in f)
                if req in on: o2,ca,j=on,'0',i
                else: o2=(req,'q') if a==0 else ('p',req); ca='1w'[a]; j=(i+1)%len(word)
                for t,b in ([(off,'0')] if req in off else [((req,off[1]),'1'),((off[0],req),'w')]):
                    D=add(poly[ca],rb(r,b),-1)
                    assert nonneg(add(add(phi(*tab[i][lab(on,off)],l,h),phi(*tab[j][lab(o2,t)],l,h),-1),D,-1),l,h),(k,i,off,req,t); n+=1
    print(k,'ok',n)
