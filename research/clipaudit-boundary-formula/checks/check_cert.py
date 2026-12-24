"""Checks cert_small.txt, cert_mid_0.txt, cert_mid_1.txt with program B only (progB.py) and mpmath erfc at 40 digits.
Line: nlo nhi end alpha p riskA alpha'. Uses: R_n(b) nondecreasing in n (same parity; odd n: b>sqrt 2), F decreasing in alpha, increasing in n.
usage: check_cert.py [upto=N] NPROC files"""
import sys
from fractions import Fraction as Fr
from multiprocessing import Pool
from mpmath import mp
from progB import riskB
from files import data,num,upto
if not __debug__: sys.exit("run without -O")
mp.dps=40
AL={0:Fr(44466,10**7),1:Fr(45963,10**7)}
def chk(l):
    nlo,nhi,end,al,p,r,a2=l
    z=(mp.mpf(p)/10**6-1-mp.mpf(75)/1000*mp.log(nlo))/(mp.mpf(7)/10)
    okF=mp.erfc(z/mp.sqrt(2))/2>=mp.mpf(al.numerator)/al.denominator       # p/1e6<=F(nlo,al)
    if end==1 and nlo>1000: assert p*p>2*10**12                            # b>sqrt2 : odd monotonicity
    if nlo>1000: assert p>=10**6
    lo,hi=riskB(nhi,end,p); return okF and Fr(hi)<=a2 and abs(r-hi)<=1e-7*hi+1e-11
if __name__=='__main__':
    TOP,arg=upto(sys.argv); chains={}
    for f in arg[1:]:
        for l in data(f):
            a=l.split()
            if int(a[0])>TOP: continue
            k=(int(a[0]),int(a[1]),int(a[2])); chains.setdefault(k,[]).append(k+(Fr(a[3]),int(a[4]),num(a[5]),Fr(a[6])))
    good=[]; todo=[]
    for k,c in chains.items():
        assert c[0][3]==Fr(1,2); assert all(x[6]==y[3] for x,y in zip(c,c[1:])); assert all(x[6]<x[3] for x in c)
        if c[-1][6]<=AL[k[2]]: good.append(k); todo+=c
    # coverage
    for e in (0,1):
        cov=set()
        for lo,hi,x in good:
            if x==e: cov.update(range(lo,hi+1,2)); assert lo%2==hi%2==e
        N=TOP//2*2+e if TOP==10**6 else TOP; miss=[n for n in range(2-e,N+1,2) if n not in cov]; print('parity',e,'not covered up to',N,':',miss); assert miss==([] if e==0 else [1,3])
    todo.sort(key=lambda l:-l[1]); print(len(good),'blocks',len(todo),'lines',flush=True)
    with Pool(int(arg[0])) as P: res=P.map(chk,todo,chunksize=4)
    print('failed lines:',[l for l,r in zip(todo,res) if not r]); assert all(res); print('ALL OK')
