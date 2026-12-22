"""Gap function near the 4CL ice fold: for land start T_eq match the coast temperature on the ocean, report flux mismatch."""
from hp import *
from multiprocessing import Pool
def g(a):
    te,Q=a; Q=mpf(Q); l=land(mpf(te),Q); t=mpf('-36.4')
    for _ in range(12):
        q=ocean(t,Q); q2=ocean(t+mpf(10)**-18,Q); d=(q[0]-l[0])/((q2[0]-q[0])*mpf(10)**18); t-=d
        if abs(d)<mpf(10)**-20: break
    return te,Q,float(l[1]-ocean(t,Q)[1]),float(t),len(l[2]),float(d)
if __name__=='__main__':
    te=['-4.5','-4','-3.5','-3.2','-3','-2.9','-2.86','-2.8','-2.7','-2.5','-2.3','-2.1']
    with Pool(4) as p:
        for Q in ('288','288.5','288.75','289','289.5','290'):
            R=p.map(g,[(t,Q) for t in te]); print('Q',Q,' '.join(f'{r[0]}:{r[2]:+.4f}' for r in R),'| max |dT|',max(abs(r[5]) for r in R),flush=True)
