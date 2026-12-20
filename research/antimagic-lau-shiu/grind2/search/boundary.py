from fractions import Fraction as F
def choose(a,b):
    m=4*b-1
    D=(m-b)&-(m-b)
    N=a*b
    best=(-1,)
    for k in range(2,2*N):
        z=k+F(1,D)
        X=b*((2*m+2)*N+1-z)
        residue=int(a*X)%a
        p=F(N+1,2)+m*z
        # Balance the first matching slack with the V excess.
        f=F(1,a);alpha=F(b+m,2*b)
        y=(p-F(b+1,2)+b*(1+z))/(alpha*(1-f)+1-2*f)
        y2=(p+F(-b-1,2))/(alpha*(1-f))
        for diff in [residue+a*(int((u-residue)/a)+d) for d in [0,-1,1] for u in (y,y2)]:
            L=X-F(diff,a)
            H=L+diff
            Q=N*(2*m+1)
            V=(2*m+1)*(Q+1)-H-L-F(m-b,b)*X
            atoms=[]
            for n,x,u in [(1,H,L),(a-1,L,H)]:
                pm=p-F(b+m,2*b)*(x-X)
                atoms.extend([(pm,b*n),((u-pm)/m,b*m*n),((V-pm)/m,b*m*n)])
            s=t=0;sl=Q
            for val,w in sorted(atoms)[:-1]:
                s+=w*val;t+=w
                sl=min(sl,(s-t*(t+1)/2)/min(t,Q-t))
            if sl>best[0]:
                best=sl,(a,b,m,1,int(H),int(L),int(V))
    return best
if __name__=='__main__':
    import sys
    for param in sys.argv[1:]:
        a,b=map(int,param.split(','))
        if a<4 or a%2 or b<3 or not b%2 or a%((3*b-1)&-(3*b-1)):
            raise ValueError('expected candidate boundary parameters a,b')
        merit,args=choose(a,b)
        if merit<0:raise ValueError('no target')
        print(*args,flush=True)
