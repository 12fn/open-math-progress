"""Recomputes the numbers printed in README.md and PRIOR_WORK.md: the table (exact beta, formula (7), G) and the comparison with the bound of Howard, Ramdas, McAuliffe and Sekhon.
beta: betatab*.txt, each value confirmed here by program B (risk at beta is at most alpha, at beta-0.0001 it is larger)."""
import sys
from fractions import Fraction as Fr
from mpmath import mp
from progB import riskB
from files import data
mp.dps=30; f=mp.mpf
z=lambda a:mp.sqrt(2)*mp.erfinv(1-2*a) if a>f(10)**-8 else mp.findroot(lambda x:mp.log(mp.erfc(x/mp.sqrt(2))/2)-mp.log(a),mp.sqrt(-2*mp.log(a))-f('0.3'))
F=lambda n,z:1+f(75)/1000*mp.log(n)+f(7)/10*z
G=lambda n,z:f(1)/4+f(7)/10*mp.log(mp.log(n))+f(55)/100*z+z*z/20
H=lambda n,a:f(17)/10*mp.sqrt(mp.log(mp.log(2*n))+f(72)/100*mp.log(f('5.2')/a))
beta={}
for t in ('betatab.txt','betatab_odd.txt'):
    for l in data(t): n,a,b=l.split(); beta[int(n),Fr(a)]=b
TABLE='''100 1/20 2.2361 2.4968 2.3590
1000 1/20 2.5458 2.6695 2.6428
1001 1/20 2.5575 2.6696 2.6429
10000 1/10 2.4962 2.5879 2.5912
10000 1/100 3.2864 3.3192 3.3543
1000000 1/2 1.8889 2.0362 2.0881
1000000 1/20 3.0001 3.1876 3.1280
1000000 1/100 3.5278 3.6646 3.6381
10000 1/1000 3.9001 3.8539 3.9813
1000000 1/10000000000 7.0290 6.4891 7.6101'''
bad=[]
for l in TABLE.split('\n'):
    n,a,*w=l.split(); n=int(n); a=Fr(a); x=z(f(a.numerator)/a.denominator); g=[beta[n,a],'%.4f'%F(n,x),'%.4f'%G(n,x)]
    p=round(float(g[0])*10**4)*100; assert Fr(riskB(n,n%2,p,14.5)[1])<=a<Fr(riskB(n,n%2,p-100,14.5)[0]),l
    print(n,a,*g); bad+=[] if g==w else [(l,g)]
assert not bad,bad
c=[]
for n,a in ((10**6,f(5)/100),(10**6,f(10)**-12)): c+=['%.2f'%H(n,a),'%.2f'%G(n,z(a))]
print('Howard et al. against G: n=10^6, alpha=0.05: %s, %s; alpha=10^-12: %s, %s'%tuple(c)); assert c==['4.17','3.13','8.29','8.43']
x=[]
for n in (100,10**4,10**6,10**9):
    lo,hi=f(4),f(30)
    for _ in range(80):
        m=(lo+hi)/2; a=f(10)**-m
        if H(n,a)>G(n,z(a)): lo=m
        else: hi=m
    x.append('%.1f'%lo)
print('the two agree at alpha=10^-x, x =',x,'for n=100, 10^4, 10^6, 10^9'); assert x==['15.9','12.6','10.7','8.8']
print('ALL OK')
