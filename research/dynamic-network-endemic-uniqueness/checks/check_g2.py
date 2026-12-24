# Exact check of the numbers of section 8 of proof.md. gamma = 0, mu = 1, n = 2.
# G3(F+,L) = <x1 x2>/<x1 p> with x1,x2 from the site equations. Exact: int e^{-a} x(a) (x) x(a) da = (I - V(+)V)^{-1} e0(x)e0 (9 x 9, fractions).
# Second route: direct integration of the site equations with adaptive steps (floating point).
import sys
if sys.flags.optimize: raise SystemExit('refuse to run under -O')
from fractions import Fraction as Fr
import numpy as np
from scipy.integrate import solve_ivp
def V_of(r,sig,beta,y,L):                      # y = F+/F; rates written from the model: pairing, separation or partner's death (sig+1), infection
    s=sig+1;return [[-r,s,s],[r*(1-y),-(s+beta*L),0],[r*y,beta*L,-(s+beta)]]
def exact(r,sig,beta,y,L):
    V=V_of(r,sig,beta,y,L);A=[[Fr(0)]*9+[Fr(0)] for _ in range(9)];A[0][9]=Fr(1)
    for i in range(3):
        for j in range(3):
            A[3*i+j][3*i+j]+=1
            for l in range(3): A[3*i+j][3*l+j]-=V[i][l];A[3*i+j][3*i+l]-=V[j][l]
    B=[row[:] for row in A]
    for c in range(9):                          # fraction elimination with back substitution
        q=next(i for i in range(c,9) if B[i][c]!=0);B[c],B[q]=B[q],B[c]
        for i in range(c+1,9):
            f=B[i][c]/B[c][c]
            if f: B[i]=[a-f*b for a,b in zip(B[i],B[c])]
    m=[Fr(0)]*9
    for i in range(8,-1,-1): m[i]=(B[i][9]-sum(B[i][j]*m[j] for j in range(i+1,9)))/B[i][i]
    assert all(sum(a*b for a,b in zip(row,m))==row[9] for row in A)
    M=[m[3*i:3*i+3] for i in range(3)];assert all(M[i][j]==M[j][i]>0 for i in range(3) for j in range(3))
    return M[1][2]/sum(M[1])
def numeric(r,sig,beta,y,L):
    V=np.array([[float(z) for z in row] for row in V_of(r,sig,beta,y,L)])
    def f(a,z):
        x=z[:3];e=np.exp(-a);return np.r_[V@x,e*x[1]*x[2],e*x[1]*x.sum()]
    q=solve_ivp(f,(0,60),[1,0,0,0,0],method='Radau',rtol=1e-10,atol=1e-15);assert q.success;return q.y[3,-1]/q.y[4,-1]
def model(r,sig): F=(sig+2)/(sig+2+r);rho=r/F;assert F*(sig+2+rho*F)==sig+2;return F,rho
if __name__=='__main__':
    r=Fr(1000);sig=Fr(1,10);beta=Fr(1000);y=Fr(19,20);F,rho=model(r,sig)
    a=exact(r,sig,beta,y,Fr(1,2));c=exact(r,sig,beta,y,Fr(1))
    assert a>c and a/c>1+Fr(54,1000)
    for L,v in((Fr(1,2),a),(Fr(1),c)): assert abs(numeric(r,sig,beta,y,L)/float(v)-1)<1e-6
    print('monotonicity fails: rho=%s sigma=%s beta=%s n=2, F+=%s: G(L=1/2)=%.9f > G(L=1)=%.9f, ratio %.6f'%(rho,sig,beta,y*F,a,c,a/c))
    r=Fr(1000);sig=Fr(1,10);beta=Fr(500);F,rho=model(r,sig);t=Fr(1,2)
    e=exact(r,sig,beta,Fr(19,20),Fr(1,20));h=exact(r,sig,beta,t*Fr(19,20),t*Fr(1,20))
    assert t*e>4*h
    for yy,L,v in((Fr(19,20),Fr(1,20),e),(Fr(19,40),Fr(1,40),h)): assert abs(numeric(r,sig,beta,yy,L)/float(v)-1)<1e-6
    print('sublinearity fails: rho=%s sigma=%s beta=%s n=2, E=(F+,L)=(%s,1/20), t=1/2: G(tE)=%.9f < t G(E)=%.9f, ratio %.6f'%(rho,sig,beta,Fr(19,20)*F,h,t*e,t*e/h))
    s0=exact(Fr(1000),Fr(0),Fr(500),Fr(19,20),Fr(1,20))/2/exact(Fr(1000),Fr(0),Fr(500),Fr(19,40),Fr(1,40));print('sigma=0 version ratio %.6f'%s0);assert abs(float(s0)-4.356)<1e-3
    # control: a mild parameter set where both conditions hold at the same pair of points
    r=sig=beta=Fr(1);assert exact(r,sig,beta,Fr(1,2),Fr(1,2))<exact(r,sig,beta,Fr(1,2),Fr(1));assert exact(r,sig,beta,Fr(1,4),Fr(1,4))>exact(r,sig,beta,Fr(1,2),Fr(1,2))/2
    print('ALL OK')
