"""Program B confirms the tables betatab.txt, betatab_odd.txt (risk at beta<=alpha, at beta-0.0001 above alpha), then recomputes the percentages for G and (7) with mpmath. usage: NPROC"""
import sys
from multiprocessing import Pool
from fractions import Fraction as Fr
from mpmath import mp
from progB import riskB
from files import data
if not __debug__: sys.exit("run without -O")
def job(x):
    n,a,p=x; hi=riskB(n,n%2,p,14.5)[1]; lo=riskB(n,n%2,p-100,14.5)[0]; return x,Fr(hi)<=a*(1+Fr(1,10**9)) and Fr(lo)>a*(1-Fr(1,10**9))
if __name__=='__main__':
    J=[]
    for f in ('betatab.txt','betatab_odd.txt'):
        for l in data(f): n,a,b=l.split(); J.append((int(n),Fr(a),round(float(b)*10**4)*100))
    with Pool(int(sys.argv[1])) as P:
        bad=[x for x,ok in P.imap_unordered(job,sorted(J,key=lambda x:-x[0])) if not ok]
    print('rows',len(J),'not confirmed',bad); assert not bad
    z=lambda a:mp.sqrt(2)*mp.erfinv(1-2*mp.mpf(a.numerator)/a.denominator)
    G=lambda n,z:mp.mpf(1)/4+mp.mpf(7)/10*mp.log(mp.log(n))+mp.mpf(55)/100*z+z*z/20
    F=lambda n,z:1+mp.mpf(75)/1000*mp.log(n)+mp.mpf(7)/10*z
    S=[]
    for nm,f in (('G',G),('(7)',F)):
        e=[(float(f(n,z(a))/(mp.mpf(p)/10**6)-1),n,a) for n,a,p in J]; t=[x for x in e if x[2]>=Fr(1,100)]; u=[x for x in t if x[2]<=Fr(1,5)]
        print(nm,'cells',len(t),'mean %.4f'%(sum(x[0] for x in t)/len(t)),'max %.4f at n=%d alpha=%s'%max(t),'; alpha<=0.2 max %.4f at n=%d alpha=%s'%max(u),'; all alpha max %.4f at n=%d alpha=%s, min %.4f'%(max(e)+(min(e)[0],)))
        S.append(['%.4f'%x for x in (sum(x[0] for x in t)/len(t),max(t)[0],max(u)[0],max(e)[0])]); assert len(t)==119
    assert len(J)==187 and S==[['0.0539','0.1422','0.0692','0.3179'],['0.0567','0.1650','0.1216','0.1650']]; print('ALL OK')
