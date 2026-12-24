"""Long run of two of the certified starts without ants inside (Theorem L'), model from an edge list, 60 digits, no certified rounding.
The control has pheromone 1 instead of 1e60 or 1e30 on the pair: there the best path wins."""
import sys
if not __debug__: sys.exit("run without -O")
from mpmath import mp, mpf
mp.dps=60
E=['sv','vd','sw','wd','vx','xv']
def run(e,m,K,Q,T):
    p={'sv':mpf(1)/2,'vd':mpf(1)/2,'sw':mpf(2),'wd':mpf(2),'vx':Q,'xv':Q}; F=dict.fromkeys('vwxd',mpf(0)); B=dict.fromkeys('vwxs',mpf(0)); surv={'v':m,'x':m,'w':K}
    for t in range(T):
        F['s']=mpf(1); B['d']=mpf(1); out={}; inn={}
        for a in E: out[a[0]]=out.get(a[0],0)+p[a]; inn[a[1]]=inn.get(a[1],0)+p[a]
        NF=dict.fromkeys('vwxd',mpf(0)); NB=dict.fromkeys('vwxs',mpf(0))
        for a in E:
            x=F[a[0]]*p[a]/out[a[0]]; y=B[a[1]]*p[a]/inn[a[1]]; NF[a[1]]+=surv.get(a[1],1)*x; NB[a[0]]+=surv.get(a[0],1)*y; p[a]=(1-e)*p[a]+e*(x+y)
        F,B=NF,NB
    return p
for e,l,kn,k,T in (('.9',4,90,60,60000),('.5',4,16,30,100000)):
    m=1-mpf(10)**-l; K=1-mpf(kn)*mpf(10)**-5; e=mpf(e)
    p=run(e,m,K,mpf(10)**k,T); share=max(p['sv']/(p['sv']+p['sw']),p['vd']/(p['vd']+p['wd']))
    assert share<mpf(10)**-20 and max(p['vx'],p['xv'])<mpf(10)**-1 and abs(p['sw']-1-K)<mpf(10)**-20, (mp.nstr(share,5),{a:mp.nstr(z,5) for a,z in p.items()})
    print('eps',e,'share of P* at',T,mp.nstr(share,5),'cycle pheromone',mp.nstr(p['vx'],5))
    c=run(e,m,K,mpf(1),T*8); sc=min(c['sv']/(c['sv']+c['sw']),c['vd']/(c['vd']+c['wd'])); print('  control Q=1, share of P* at',8*T,mp.nstr(sc,8)); assert sc>mpf('.99')
print("ALL OK")
