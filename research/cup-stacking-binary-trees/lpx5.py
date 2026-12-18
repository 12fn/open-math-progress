import numpy as np
from lpx import edges
from lpx3 import mats
np.set_printoptions(linewidth=200,precision=3,suppress=True)
for (par,d,m) in [(0,1,4),(0,2,4),(1,2,5),(0,3,5)]:
    E=edges(par,d,m); A,B=mats(E,m)
    M=np.vstack([A,B])           # left null space: z^T M = 0
    u,s,vt=np.linalg.svd(M.T)    # M^T z = 0
    null=vt[np.sum(s>1e-9):]
    print('case',par,d,m,'left-null dim',null.shape[0])
    # rational-ish basis via rref on the B-part
    for z in null:
        z=z/np.abs(z[-4:]).max() if np.abs(z[-4:]).max()>1e-9 else z
    # get basis in terms of g: solve for each null vector
    import itertools
    G=null[:,-4:]; Phi=null[:,:-4]
    # orthogonal combos to make g = (1,1,1,1), (0,1,2,3), and others
    for g in ([1,1,1,1],[0,1,2,3],[1,-1,1,-1],[0,1,0,-1],[1,0,-1,0]):
        c,res,rk,sv=np.linalg.lstsq(G.T,np.array(g,float),rcond=None)
        err=np.abs(G.T@c-g).max()
        if err<1e-9:
            phi=-(Phi.T@c)
            print('  g=',g,' => g.out = sum phi*Y with phi by class:'); print(phi.reshape(m,4))
