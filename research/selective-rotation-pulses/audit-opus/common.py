"""Referee code, written from Eq. (1)-(2) of arXiv:2010.12454v2. Shares nothing with check.py."""
import numpy as np
from math import pi, sqrt, sin, cos, acos
def L_(d): return 2*pi/sqrt(1+d*d)
def tau(r,d): return sqrt(max(0.,4*pi*pi-r*r))/d
def F(A,d):                      # Theorem 2, fixed area
    A=abs(A); L=L_(d); m=int(A//L); r=A-m*L
    if r<1e-12: return m*L
    if L-r<1e-12: return (m+1)*L
    return min(m*L+tau(r,d),(m+1)*L+tau(L-r,d))
def Fgate(phi,d):                # Theorem 2, matrix target
    top=F(phi,d); J=int(top/(2*pi))+2
    return min(F(phi+2*pi*j,d) for j in range(-J,J+1))
def const_brute(phi,d,J=60,K=80):# every constant gate, by brute force over both integers
    best=1e99
    for j in range(-J,J+1):
        a=phi+2*pi*j
        for k in range(1,K):
            s=(2*pi*k)**2-a*a
            if s<=0: continue
            t=sqrt(s)/d
            if abs(a)<=t*(1+1e-14): best=min(best,t)
    return best
def gen(u,z): return np.array([[0,z,0],[-z,0,u],[0,-u,0.]])   # Eq. (1) with omega_y=0
def rk4(pulses,z,n=4000):        # honest ODE integration of Eq. (1), no exponential formula
    U=np.eye(3)
    for u,t in pulses:
        G=gen(u,z); h=t/n
        for _ in range(n):
            a=G@U; b=G@(U+h/2*a); c=G@(U+h/2*b); e=G@(U+h*c)
            U=U+h/6*(a+2*b+2*c+e)
    return U
def quat(u,t,z):                 # SU(2) lift as (scalar, vector)
    W=sqrt(u*u+z*z); s=sin(W*t/2)/W if W else t/2
    return np.array([cos(W*t/2),-u*s,0,-z*s])
def qm(p,q):
    return np.concatenate([[p[0]*q[0]-p[1:]@q[1:]],p[0]*q[1:]+q[0]*p[1:]+np.cross(p[1:],q[1:])])
def qword(pulses,z):
    q=np.array([1.,0,0,0])
    for u,t in pulses: q=qm(quat(u,t,z),q)
    return q
def gate_error(pulses,phi,d,quick=False):
    if quick:
        a=sum(u*t for u,t in pulses)
        return max(abs(sin((a-phi)/2)),np.linalg.norm(qword(pulses,d)[1:]))
    X=np.array([[1,0,0],[0,cos(phi),sin(phi)],[0,-sin(phi),cos(phi)]])  # exp(phi eps_x)
    return max(abs(rk4(pulses,0.)-X).max(),abs(rk4(pulses,d)-np.eye(3)).max())
def four(phi,d):
    w=sqrt(1+d*d);B=2*pi+phi;c=-cos(w*B/4)/d**2
    if abs(c)>1: return None
    T=4*(2*pi-acos(c))/w
    if T<B: return None
    return [(1,(T+B)/4),(-1,(T-B)/4)]*2
def two(phi,d):
    L=L_(d);t=tau(phi-L,d); return [(1,L),((phi-L)/t,t)]
