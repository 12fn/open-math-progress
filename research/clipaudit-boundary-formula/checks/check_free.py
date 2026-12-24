"""Program B for the fair walk: repeats free_table.txt (all p, all horizons) and writes freeB.txt (to build/out) for check_large.py.
usage: check_free.py NPROC"""
import sys, math
import numpy as np
from fractions import Fraction as Fr
from multiprocessing import Pool
from mpmath import mp
from progB import thr,U
from files import data,out as outf,num
if not __debug__: sys.exit("run without -O")
mp.dps=40
H=[int(x) for x in data('horizons.txt').read().split()]
FLB=7.5
def free(p):
    y=np.array([1.0]); top=0; hit=lost=0.0; m=0; out=[]; hs=set(H)
    for t in range(1,H[-1]+1):
        z=np.empty(y.size+1); z[0]=y[0]; z[-1]=y[-1]; np.add(y[:-1],y[1:],out=z[1:-1]); z*=0.5; top+=1; y=z
        if t>m: s=thr(p,t); m=(s*s*10**12)//(p*p)
        if top>=s: hit+=float(y[0]); y=y[1:]; top-=2
        if t%256==0:
            cut=int((top+FLB*math.sqrt(t))/2)+2
            if cut<y.size: lost+=float(y[cut:].sum()); y=y[:cut].copy()
        if t in hs: e=4*t*U; out.append((hit*(1-e),(hit+lost)*(1+e)*(1+1e-12)))
    return out
def Q(z): return mp.erfc(z/mp.sqrt(2))/2
if __name__=='__main__':
    A={}
    for l in data('free_table.txt'):
        n,p,h,_=l.split(); A[int(n),int(p)]=num(h)
    ps=sorted({p for _,p in A})
    with Pool(int(sys.argv[1])) as P: B=dict(zip(ps,P.map(free,ps,chunksize=1)))
    with open(outf('freeB.txt'),'w') as f:
        for p in ps: f.write('%d %s\n'%(p,' '.join(x[1].hex() for x in B[p])))
    # true value T: Blow<=T<=Bup. Program A gives T<=A<=T+(mass given up at -7 sqrt t), the last <=P(fair walk reaches 7 sqrt t by T0)=:w
    w=num(data('free7.txt').read().split()[2])
    bad=[(h,p) for p in ps for i,h in enumerate(H) if not B[p][i][0]<=A[h,p]<=B[p][i][1]+w]
    dl=max(A[h,p]-B[p][i][0] for p in ps for i,h in enumerate(H)); print('w',w,'largest A-Blow',dl,'smallest',min(A[h,p]-B[p][i][0] for p in ps for i,h in enumerate(H)))
    print('rows outside the bracket:',bad); assert not bad; print('ALL OK')
