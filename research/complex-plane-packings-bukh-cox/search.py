"""Optional numerical discovery. Run via ./run python search.py.
The output regenerated.txt needs the independent check12.py verification.
"""
import numpy as np
from itertools import combinations
from scipy.optimize import least_squares
t=(3-np.sqrt(3))/2
w=np.exp(2j*np.pi/3)
pairs=list(combinations(range(5),2))
quads=list(combinations(range(5),4))
P=np.array([[pairs.index(e) for e in combinations(s,2)] for s in quads]).T

def setup(weights,offset):
    global spaces
    spaces=[np.where([(weights[i]+weights[j]-offset)%3==a for i,j in pairs])[0] for a in range(3)]
    print(spaces)

def unpack(x):
    u=[]
    i=0
    for n in [3,4,3]:
        q=x[i:i+2*n*n].reshape((2,n,n))
        u.append(q[0]+1j*q[1])
        i+=2*n*n
    return u

def cols(u):
    # For each sector use the last two unitary columns on the two
    # nonconstant Fourier modes of three points. Add the centres in
    # the first available coordinates. Unitarity then gives (2).
    V=np.zeros((10,4),complex)
    for k,(s,M) in enumerate(zip(spaces,u)):
        V[s,0]=M[:,0]*(np.sqrt(t) if k==0 else 1)
        V[s,1:]=M[:,-2:]@np.array([[1,w,w*w],[1,w*w,w]])/np.sqrt(3)
        if k!=2: V[s,1:]+=M[:,k:k+1]*np.sqrt(t*(1+k)/3)
    return V

def complexeq(u):
    V=cols(u)
    a,b,c,d,e,f=V[P]
    return (a*f-b*e+c*d)

def cost(x):
    # Solve for three unitaries using all five Pfaffians per representative.
    # This redundancy is removed for certification.
    u=unpack(x)
    g=np.hstack([(M.conj().T@M-np.eye(len(M)))[np.triu_indices(len(M))] for M in u])
    p=np.hstack((g,complexeq(u).ravel()))
    return np.r_[p.real,p.imag]
# Independent formulation for the certificate uses coordinates of representatives.
# Coordinates ordered (representative, edge, real/imaginary).

def equations(X):
    s=X[0]
    v=X[1:].reshape(4,10,2)
    z=v[:,:,0]+1j*v[:,:,1]
    out=[s*s-3]
    for k,I in enumerate(spaces):
        n=len(I)
        W=z[:n,I]
        G=W.conj() @ W.T
        H=np.zeros((n,n),dtype=X.dtype)
        H[0,0]=((3-s)/2 if k==0 else 1)
        if k==0: H[0,1:]=H[1:,0]=(s-1)/2
        H[1:,1:]=np.eye(n-1)+[(1-s)/6,(2-s)/3,(s*0-1)/3][k]
        for i in range(n):
            for j in range(i,n):
                out.append(6*(G[i,j].real-H[i,j]))
                if j!=i: out.append(G[i,j].imag)
        if k!=1:
            for c in np.sum(z[1:,I],axis=0)-(s if k==0 else 0)*z[0,I]:
                out.extend([c.real,c.imag])
    for a,b,c,d,e,f in z[:,P[:,:3]].transpose(0,2,1).reshape(-1,6):
        q=a*f-b*e+c*d
        out.extend([q.real,q.imag])
    return np.array(out)


def main():
    setup([0,0,1,1,2],0)
    r=least_squares(cost,np.random.default_rng(0).normal(size=68)*.4,method='lm',max_nfev=250)
    Z=cols(unpack(r.x)).T
    X=np.r_[np.sqrt(3),np.stack([Z.real,Z.imag],axis=-1).ravel()]
    if max(abs(equations(X)))>=1e-10:
        raise RuntimeError('Numerical solve did not converge')
    # The Jacobian of a quadratic by central differences. No rounding
    # guarantee needed here or for any other step in this script.
    J=np.stack([(equations(X+e)-equations(X-e))/2 for e in np.eye(len(X))],axis=-1)
    R=np.linalg.pinv(J)
    # polish with extra precision
    import mpmath as mp
    mp.mp.dps=42
    x=np.array([mp.mpf(i) for i in X])
    # use mpmath complex numbers for object arrays
    for _ in range(2):
        x=x-R@equations(x)
    print('residual',max(abs(equations(x))), 'max direction',abs(R).max())
    S=10**24
    with open('regenerated.txt','w') as f:
        for y,row in zip(x,R):
            print(int(mp.nint(y*S)),*np.rint(row*10**9).astype(np.int64),file=f)

if __name__=='__main__': main()
