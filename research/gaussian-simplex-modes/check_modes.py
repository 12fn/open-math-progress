"""Independent multistart search directly on sums of spatial Gaussian kernels."""
import sys
from pathlib import Path
import numpy as np
from collections import Counter

def search(w,B,random):
    q = len(w)
    centers = np.sqrt(B)*np.eye(q)
    subsets = ((np.arange(1,2**q)[:,None] >> np.arange(q)) & 1)
    faces = (subsets/subsets.sum(axis=1,keepdims=True)) @ centers
    x = np.vstack((faces, random.dirichlet(np.ones(q),32) @ centers))
    n = len(x)
    solutions = []
    missed = 0
    for iteration in range(4000):
        # Spatial mean shift. Each displacement is grad log(sum of raw kernels).
        delta = centers[None,:,:] - x[:,None,:]
        kernels = w*np.exp(-.5*np.einsum('sij,sij->si',delta,delta))
        mass = kernels.sum(axis=1)
        grad = np.einsum('si,sij->sj',kernels,delta)/mass[:,None]
        done = np.max(abs(grad),axis=1) < 2e-12
        for j in np.flatnonzero(done):
            v = x[j]
            if any(np.max(abs(v-u)) < 1e-7 for u in solutions):
                continue
            h = (delta[j].T*kernels[j])@delta[j]/mass[j]-np.eye(q)
            # Hessian of the density divided by density, no branch information.
            if np.linalg.eigvalsh(h)[-1] < -1e-8:
                solutions.append(v)
            else:
                missed += 1
        x = (x+grad)[~done]
        if len(x) == 0:
            break
    return np.array(solutions),n,missed,len(x)

if __name__ == '__main__':
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from scalar import solve
    rng = np.random.default_rng(122207)
    print('q cases starts nonmax unfinished max_coordinate_error histogram(count:cases)')
    for q in range(4,9):
        hist = Counter()
        starts = nreject = unfinished = 0
        worst = 0.
        cases = []
        for i in range(15):
            # Random widths for edge sqrt(2). Include close and dispersed weights.
            spread = [.006,.09,.6,2.,.025][i%5]
            w = np.exp(rng.uniform(-spread,0.,q))
            sigma = rng.uniform(.29,.85) if i%5 else rng.uniform(1.025,1.092)/np.sqrt(q)
            cases.append((w,1/sigma**2))
        for weights,B in cases:
            found,n,rej,left = search(weights,B,rng)
            starts += n
            nreject += rej
            unfinished += left
            expected,window = solve(list(weights),B)
            assert (len(expected) == q+1) == (window is not None and window[0]<B<window[1])
            if window:
                _,larger = solve(list(np.sqrt(weights)),B)
                assert larger and larger[0] <= window[0] and larger[1] >= window[1]
            assert len(found) == len(expected), (q,B,weights,found,expected)
            distances = np.max(abs(found[:,None,:]-np.array(expected)[None,:,:]),axis=2)
            error = max(distances.min(axis=0).max(),distances.min(axis=1).max())
            assert error < 1e-7
            worst = max(worst,error)
            hist[len(found)] += 1
        print(q,len(cases),starts,nreject,unfinished,'%.3g'%worst,dict(sorted(hist.items())))
    print('Separate tied and equal weight samples')
    for w,B in [([1,1,1],2.9),([1,1,1,1],3.55),([1,1,.98,.91],3.51),
                ([1,1,.1,.05],2.1),([1,1,.1,.05],2.7),([1,1,1,.65,.5],4.3)]:
        found,n,rej,left = search(np.array(w),B,rng)
        expected,window = solve(w,B)
        print(w,B,len(found),len(expected),'nonmax',rej,'unfinished',left)
        assert len(found) == len(expected)
