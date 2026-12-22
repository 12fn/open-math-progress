# decide realizability of the leftover Gram matrices by integer programming over sign rows (first column +)
import sys,json,subprocess,numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
def rows(N): return np.array([[1]+[1-2*((k>>i)&1) for i in range(N-1)] for k in range(2**(N-1))])
def test(S,t):
    S=np.array(S);N=len(S);K=S+t*(N*np.eye(N,dtype=int)-1);Y=rows(N)
    ev=np.linalg.eigvalsh(K.astype(float))[0]
    iu=np.triu_indices(N,1);A=np.array([Y[:,i]*Y[:,j] for i,j in zip(*iu)]);b=K[iu]
    A=np.vstack([A,np.ones(len(Y))]);b=np.append(b,K[0,0])
    lp=milp(np.zeros(len(Y)),constraints=LinearConstraint(A,b,b),bounds=Bounds(0,np.inf))
    ip=milp(np.zeros(len(Y)),constraints=LinearConstraint(A,b,b),integrality=np.ones(len(Y)),bounds=Bounds(0,np.inf),options={'time_limit':300})
    return ev,lp.status,ip.status,ip.message
if __name__=='__main__':
    jobs=[(8,2,1,[1201,1036,874,715,559,407,261,121]),(8,5,2,[2864,2577,2296,2023,1760]),(12,9,4,[16058,15406,14763,14130,13507,12899,12310])]
    from verify import Sdet,P
    for N,r,t,c in jobs:
        for a,M in enumerate(c):
            for u in range(a%2,N//2+1,2):
                o=subprocess.run(['./enum']+list(map(str,(N,r,a,u,M))),capture_output=True,text=True).stdout.split('\n')[:-1]
                for l in o:
                    v=list(map(int,l.split()));S=[v[i*N:i*N+N] for i in range(N)]
                    D=Sdet(S,N,t)
                    if D>P(N-1,r,t): print(N-1,r,t,'a',a,'u',u,D,P(N-1,r,t),'next t ok',Sdet(S,N,t+1)<=P(N-1,r,t+1),'g',[sum(x) for x in S],'min eig, LP, IP (2=infeasible)',test(S,t),flush=True)
