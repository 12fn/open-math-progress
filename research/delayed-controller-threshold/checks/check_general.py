"""Theorem 8 (general feedback F) from the delay equation v'=-w F(v(t-1)), v=1 before 0. Floating point,
32 elements per unit interval (breakpoints = integers), Clenshaw-Curtis type integration, two resolutions."""
import sys
if sys.flags.optimize: sys.exit('refusing to run under -O')
import numpy as np
def sol(F,w,T,m=9,n=32):
    x=np.cos(np.pi*np.arange(m)[::-1]/(m-1)); V=np.vander(x,m,increasing=True)
    I=(np.vander(x,m+1,increasing=True)[:,1:]-(-1.0)**np.arange(1,m+1))/np.arange(1,m+1)@np.linalg.inv(V)
    X=(np.arange(n)[:,None]+(x+1)/2)/n; U=[1-w*F(1.0)*X]
    for k in range(1,T):
        if U[-1].min()<=0: break
        inc=w*F(U[-1])@I.T/(2*n); c=np.concatenate([[0],np.cumsum(inc[:,-1])]); U.append(U[-1][-1,-1]-c[:-1,None]-inc)
    return np.array(U)
def thr(F,T=40):
    lo,hi=0.0,1.0/F(1.0)
    for _ in range(52):
        w=(lo+hi)/2; U=sol(F,w,T)
        if U.min()<=0: hi=w
        else: lo=w
    return lo
fam={'x^1.5':lambda x:x**1.5,'x^2/(1+x)':lambda x:x*x/(1+x),'x^2':lambda x:x*x,'x^2+x^3/3':lambda x:x**2+x**3/3,
     'x^3/(1+x)':lambda x:x**3/(1+x),'x^3':lambda x:x**3,'x^3/(1+3x^2)':lambda x:x**3/(1+3*x*x),'sinh(x)-x':lambda x:np.sinh(x)-x}
X=np.linspace(1e-3,1,4000)
def el(F): return X*(F(X*(1+1e-6))-F(X*(1-1e-6)))/(2e-6*X)/F(X)
R={}
for k,F in fam.items():
    g=thr(F); U=sol(F,g,5); U2=sol(F,g,5,7,51)
    assert abs(U[-1][-1,-1]-U2[-1][-1,-1])<1e-10
    R[k]=(g*F(1.0),U,el(F)); print('%-14s threshold initial speed wF(1)=%.10f'%(k,g*F(1.0)))
    for w in np.linspace(.02,1,60)/F(1.0): assert (sol(F,w,40).min()<=0)==(w>g) or abs(w/g-1)<.03   # up-set
c=0
for a in fam:
    for b in fam:
        ea,eb=R[a][2],R[b][2]
        noninc=lambda e:(np.diff(e)<=1e-7).all()
        if a!=b and (ea<=eb+1e-7).all() and (noninc(ea) or noninc(eb)):
            assert R[a][0]<R[b][0] and (R[a][1]-R[b][1])[:, :, :].min()>-1e-9,(a,b); c+=1
print(c,'ordered pairs with elasticity e_a<=e_b, one of them non-increasing: threshold speeds and curves ordered as claimed')
# amplitude form: z'=-F(z(t-1)), constant history A, F(z)/z increasing: larger A crosses, smaller does not
F=lambda x:np.sinh(x)-x
prev=False
for A in np.linspace(.5,4,80):
    GA=lambda x:F(A*x)/A
    o=GA(1.0)>=1 or sol(GA,1.0,40).min()<=0
    assert o or not prev; prev=o
assert prev; print('amplitude form: up-set in A; all assertions passed')
