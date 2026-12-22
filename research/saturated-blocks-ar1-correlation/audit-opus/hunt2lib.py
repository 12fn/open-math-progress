import numpy as np
def rand_rho(k,rng):
    h=np.arange(k);o=np.zeros(k);J=rng.integers(1,4);w=rng.dirichlet(np.ones(J+1))
    for j in range(J):
        t=10**rng.uniform(-1.5,.7)/ (k if rng.random()<.5 else 1);m=rng.integers(4)
        if m==0: g=np.exp(-(t*h)**rng.uniform(1,2))
        elif m==1: g=(1+(t*h)**2)**(-rng.uniform(.2,4))
        elif m==2: g=(1+np.cos(np.pi*rng.random()*h/(k-1)))/2
        else: g=np.where(h*t<1,(1-np.minimum(h*t,1))**2*(1+2*np.minimum(h*t,1)),0)
        o+=w[j]*g
    if rng.random()<.5: o+=w[J]*rng.choice([0,1])
    else: o+=w[J]*(h==0)
    return o/o[0]
