"""Generate two-type targets for a short range at the upper boundary."""
from fractions import Fraction as F
import json
for b in range(3,17,2):
    m=4*b-1
    D=(m-b)&-(m-b)
    for a in range(4,100,2):
        if a%D:continue
        N=a*b
        for k in range(100*D):
            z=k+F(1,D)
            X=b*((2*m+2)*N+1-z)
            residue=int(a*X)%a
            y=a*b*(1+z)/(a-2)
            diff=residue+a*((y-residue).__ceil__()//a)
            if diff<y:diff+=a
            L=X-F(diff,a)
            H=L+diff
            p=F(N+1,2)+m*z
            Q=N*(2*m+1)
            V=(2*m+1)*(Q+1)-H-L-F(m-b,b)*X
            atoms=[]
            for n,x,u in [(1,H,L),(a-1,L,H)]:
                pm=p-F(b+m,2*b)*(x-X)
                atoms.extend([(pm,b*n),((u-pm)/m,b*m*n),((V-pm)/m,b*m*n)])
            s=t=0
            for val,w in sorted(atoms):
                s+=w*val;t+=w
                if s<t*(t+1)//2:break
            else:
                print(json.dumps([a,b,int(L),int(H),int(V)]))
                break
        else:
            raise ValueError(a,b)
