"""Floating-point tests only (needs NumPy), not part of the proof. Run it in this folder.

Tests the cosine estimate and the first-contact inequality on random, clustered and
near-regular configurations. The last column counts samples with C < z * sum of
1/(4 sin(pi k/n)). That simpler inequality is false in general and is not used.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np
from comparison import F

rng=np.random.default_rng(20261222)
def paths():
    with open("paths.txt") as f:
        for header in f:
            n,m=map(int,header.split())
            p=[np.arange(n)*2*np.pi/n]
            for _ in range(m):
                p.append(np.r_[0,np.array(f.readline().split(),float)/2**50])
            p.append(np.zeros(n))
            yield n,np.array(p)

def sample(n,kind):
    if kind=="random":
        g=rng.exponential(size=n)+.002
    elif kind=="cluster":
        g=.05+rng.random(n)
        g[rng.choice(n,rng.integers(1,4),replace=False)]*=10**rng.uniform(2,4)
    elif kind=="near":
        g=1+rng.uniform(-1,1,n)*10**rng.uniform(-4,-1)
    return np.r_[0,np.cumsum(g[:-1])]*(2*np.pi/g.sum())

def test(theta,path):
    n=len(theta)
    z=abs(np.exp(1j*theta).sum())
    c=np.cos(theta-np.angle(np.exp(1j*theta).sum()))
    a=np.arange(1,n)[:,None]*2*np.pi/n
    # arc rows are indexed by k, columns by initial satellite
    arcs=np.r_[theta,theta+2*np.pi][np.arange(n)+np.arange(1,n)[:,None]]-theta
    s=np.sin(arcs/2)
    s0=np.sin(a/2)
    S=(1/(4*s)).sum(axis=0)
    L=((2/s0-s0)/4).sum()
    h0=lambda t: np.cos(t/2)/(4*np.sin(t/2)**2)
    P=.5*((arcs-a)*(h0(a)-h0(arcs))).sum()
    ratio=abs(c@S-z*L)/P
    assert ratio<=1.20001
    below=c@S<z*(.25/s0).sum()
    if path is not None:
        # First touch going from 0 towards the polygon.
        mins=arcs.min(axis=1)
        for m,p in zip(path[::-1],path[-2::-1]):
            exceed=p[1:]>mins
            if np.any(exceed):
                r=np.where(exceed,(mins-m[1:])/(p[1:]-m[1:]),np.inf)
                j=r.argmin()
                k=j+1
                touch=m+r[j]*(p-m)
                i=arcs[j].argmin()
                t=theta[:,None]-theta
                np.fill_diagonal(t,1)
                H=np.sin(t)*(1/(8*abs(np.sin(t/2))**3)-1)
                np.fill_diagonal(H,0)
                forces=H.sum(axis=1)
                actual=forces[(i+k)%n]-forces[i]
                # Compare the sorted distances to the prefix bounds (10).
                outside=arcs[k:,i]
                v=np.sort(np.minimum(outside-touch[k],2*np.pi-outside))
                E=touch[k:]-touch[k]
                w=np.array([E[(a+1)//2] if a%2 else E[a]-E[a//2]
                            for a in range(1,len(E))])
                assert np.all(np.cumsum(v)>=np.cumsum(w)-1e-9)
                bound=2*F(touch)[j]
                assert bound>0 and actual>=bound-1e-7*max(1,abs(actual))
                break
        else:
            raise ArithmeticError("no contact")
    return ratio,below

if __name__=="__main__":
    data={n:path for n,path in paths() if n in (9,14,119)}
    for n,reps in [(9,300),(14,120),(119,8),(120,8),(473,5)]:
        for kind in ("random","cluster","near"):
            results=[test(sample(n,kind),data.get(n)) for _ in range(reps)]
            print(n,kind,reps,"max ratio %.6f"%max(t[0] for t in results),
                  "samples with C<zS",sum(t[1] for t in results))
    x=np.array([465,943,1453,2036])/1000
    print("N=9 radial example",test(np.r_[-x[::-1],0,x],data[9]))
