# non-rigorous: what is left after the pole at rho?
import pickle
from mpmath import mp,mpf,nstr
mp.dps=700
a=pickle.load(open('a.pkl','rb')); mu=mpf('6.45786228759112855013093322101675329346042')
b=[a[n+1]-mu*a[n] for n in range(600)]
for n in (50,100,150,200,250,300,350,400): print(n,nstr(b[n+1]/b[n],15), nstr(b[n]/mpf(6)**n,8))
from extrap import eps
for M in (300,350,400):
    r=[b[n+1]/b[n] for n in range(M-20,M)]; e=eps(r); print(M,[nstr(x,14) for x in e[:6]])
