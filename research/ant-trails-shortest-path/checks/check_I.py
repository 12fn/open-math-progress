"""Independent check of section I of proof.md: full model in the source's own units, 60 digits, general edge list, no symmetry used."""
import sys
if not __debug__: sys.exit("refuses to run under -O")
from decimal import Decimal as D, getcontext
import random
getcontext().prec=60
E=[('s','u'),('u','d'),('u','x'),('x','u'),('s','a'),('a','b'),('b','d')]
V='uxab'
def go(dl,ph,f,b,m,T,rep,F0=None,B0=None):
    """ph: original pheromone units"""
    F={v:D(0) for v in 'sduxab'}; B=dict(F)
    if F0: F.update(F0)
    if B0: B.update(B0)
    out=[]
    for t in range(T+1):
        F['s'],B['d']=f(t),b(t)
        O={};I={}
        for e in E: O[e[0]]=O.get(e[0],0)+ph[e]; I[e[1]]=I.get(e[1],0)+ph[e]
        if t in rep: out.append((t,ph[E[0]]/O['s'],ph[E[1]]/I['d'],{v:F[v] for v in V},dict(ph)))
        fw={e:F[e[0]]*ph[e]/O[e[0]] for e in E}; bw={e:B[e[1]]*ph[e]/I[e[1]] for e in E}
        ph={e:dl*(ph[e]+fw[e]+bw[e]) for e in E}
        F={v:D(0) for v in 'sduxab'}; B=dict(F)
        for e in E:
            if e[1]!='d': F[e[1]]+=m[e[1]]*fw[e]
            if e[0]!='s': B[e[0]]+=m[e[0]]*bw[e]
    return out
one={v:D(1) for v in V}
def start(dl,x,q,y): k=dl/(1-dl); return dict(zip(E,[k*D(z) for z in (x,x,q,q,y,y,y)]))
R=random.Random(5)
if __name__=="__main__":
    print("A. zero interior flow, additive growth: shares on s->u and u->d")
    for dl,al,q0,T,xT in [(D('.5'),D('1e-4'),D(10)**20,4640,D('5.00849e-9')),(D('.1'),D('1e-4'),D(10)**20,2880,D('1.97247e-7')),(D('.5'),D('.01'),D(10)**30,4060,D('6.54178e-12'))]:
        f=lambda t:1+al*t
        o=go(dl,start(dl,1,q0,2),f,f,one,100000,(0,T,10000,20000,100000)); k=dl/(1-dl)
        assert abs(o[1][4][E[0]]/k/xT-1)<D('1e-5')          # agrees with the interval run
        print("  delta",dl,"alpha",al," ".join("t=%d: %s %s"%(r[0],format(r[1],".3e"),format(r[2],".3e")) for r in o)); assert o[4][1]<o[3][1]<o[2][1]<o[1][1]<D('1e-6') and all(abs(r[1]-r[2])<=D('1e-9')*r[1] for r in o)
        if al==D('.01'): assert abs(o[2][1]/D('1.8460e-14')-1)<D('1e-3') and abs(o[4][1]/D('8.6186e-23')-1)<D('1e-3')   # numbers of the README example
    print("B. two groups in step (section I, part b), non-symmetric perturbations of 1%, unequal f0,b0")
    for dl in (D('.1'),D('.5'),D('.9')):
        for r in range(3):
            j=lambda a: D(a)*(1+D(R.uniform(-.01,.01)))
            ph=start(dl,'1e-6',1,40); ph={e:j(v) for e,v in ph.items()}; f0,b0=j(20),j(20); al=D('.01')
            o=go(dl,ph,lambda t:f0+al*t,lambda t:b0+al*t,one,12000,(0,6000,12000),{'u':j(1),'x':D(R.uniform(0,.01)),'a':f0,'b':f0},{'u':j(1),'x':D(R.uniform(0,.01)),'a':b0,'b':b0})
            print("  delta",dl," ".join("t=%d: %s %s"%(q[0],format(q[1],".2e"),format(q[2],".2e")) for q in o)); assert o[2][1]<o[1][1]<o[0][1] and o[2][2]<o[1][2]<o[0][2]
    print("C. constant inflow f=b=1, zero-loss cycle and zero loss on s-u-d, long path loses 1-m^2")
    for dl,loss in [(D('.5'),D('.1')),(D('.1'),D('.2')),(D('.9'),D('.02'))]:
        m=dict(one); m['a']=m['b']=(1-loss).sqrt(); c=lambda t:D(1)
        o=go(dl,start(dl,'1e-6',1,2),c,c,m,20000,(0,10000,20000),{'u':D(1),'a':m['a'],'b':m['b']**2},{'u':D(1),'b':m['a'],'a':m['b']**2})
        print("  delta",dl,"loss on long path",loss," ".join("t=%d: %s %s"%(q[0],format(q[1],".2e"),format(q[2],".2e")) for q in o)); assert o[2][1]<o[1][1]<o[0][1]
    print("ALL OK")
