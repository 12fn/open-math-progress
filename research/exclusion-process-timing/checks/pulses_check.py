"""Test of pulses_exact.py from the definition, floating point: the same schedules with strictly positive, piecewise constant rates (narrow pulses, base rate 1e-6 on every bond), matrix exponentials."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and len(sys.argv)>1: raise SystemExit('unknown argument')
import numpy as np
from two_bonds_check import chain,current
from pulses_exact import P,PRINTED
for L,pr in P.items():
    U=chain(L);h=1/len(pr)
    ph=[]
    for k,a in pr:
        r=np.full(L+1,1e-6);r[k]+=-np.log(1-a/1000)/h;ph.append((r,h))
    T=sum(t for _,t in ph);mean=sum(r*t for r,t in ph)/T;J=current(U,ph);Ja=current(U,[(mean,T)]);print('%d sites:'%L,'J_per %.9f J_av %.9f gain %.6e'%(J,Ja,J/Ja-1));assert J/Ja-1>{4:.0022,5:.0026}[L] and abs(J/Ja-1-PRINTED[L])<1e-6,'gain of a pulse schedule from the definition'
print('CHECK PASSED')
