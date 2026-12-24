# Independent test of the bifurcation formula (bifg.py): follow the true small solutions of E = G(E), any gamma >= 0, by integrating the site
# equations, with beta as unknown. Formula: beta(eps) = beta_c - eps*h/(dR0/dbeta)+O(eps^2) along (Y,k) = eps*(Y0,k0)+O(eps^2), eps = k/k0.
# Step rule changed once: a fixed step 0.02 missed the 2% tolerance at one set (3.3%); check_bif_conv.py shows clean second-order convergence there.
# Now e = min(.02, .01 beta_c/slope), and the tolerance is 10 times tighter (0.2%).
import sys
if sys.flags.optimize: raise SystemExit('refuse to run under -O')
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root
def G(Fp,Fs,L,r,s,b,g,n):                     # section 0 of proof.md; mu=1; rho from F(s+1+rho F)=s+1
    F=(s+1)/(s+1+r);rho=r/F;Fm=F-Fp-Fs;k=b*L
    def f(a,z):
        x0,q,x2,et=z[:4];p=1-q;e=np.exp(-a);W=n*s*p**(n-1);U=(n-1)*x0*p**(n-2)   # q=1-p keeps accuracy for small solutions
        return [-r*x0+s*(p-x0),b*x2,rho*Fp*x0+k*rho*Fm*et-(s+b+g)*x2,x0-(s+k)*et,e*x2*(W/(1+g)+U),e*x2*(W+U),e*x2*et*p**(n-2),e*et*p**(n-1)]
    S=max(Fp/F,L,1e-9);at=np.array([1e-13,1e-13*S,1e-13*S,1e-13,1e-13*S,1e-13*S,1e-13*S,1e-13])
    z=solve_ivp(f,(0,45),[1,0,0,0,0,0,0,0],method='LSODA',rtol=1e-12,atol=at);assert z.success;z=z.y[:,-1]
    D=r+s;G1=b/(1+g+D)*z[4];return G1,b/(1+D)*z[5]-G1,(n-1)*z[6]/z[7]
def main():
    from bifg import crit,setup
    import bifg
    from mpmath import mpf,mp
    rng=np.random.default_rng(83);done=0;worst=0;signs=[];kinds=[0,0]
    while done<24:
        r,z,g=10**rng.uniform(-1,1.5,3);s=1+z;g=0. if done%3==0 else g;n=int(rng.choice([2,3,4,7]))
        bc=crit(mpf(r),mpf(s),mpf(g),n)
        if bc is None or bc>300: continue
        kinds[int(g>0)]+=1;bc*=1+mpf('1e-14');R0,h,_,(Y0,k0)=bifg.coef(mpf(r),mpf(s),bc,mpf(g),n);d=bc*mpf('1e-6')
        dR=(bifg.coef(mpf(r),mpf(s),bc+d,mpf(g),n)[0]-bifg.coef(mpf(r),mpf(s),bc-d,mpf(g),n)[0])/(2*d)
        assert abs(R0-1)<1e-12
        pred=float(-h/dR);bc=float(bc);F=(s+1)/(s+1+r);c=float(Y0/k0)
        def slope(e):                          # e = k; unknown y=Fp/(F e), f=Fs/(F e), beta
            def res(u):
                y,f,b=u[0],u[1],bc*(1+e*u[2]);a=G(y*e*F,f*e*F,e/b,r,s,b,g,n);return [a[0]/(F*e)-y,a[1]/(F*e)-f,b*a[2]/e-1]
            q=root(res,[c,c*g,0.],method='hybr',tol=1e-11);assert max(abs(np.array(res(q.x))))<1e-7,(q.message,res(q.x));return bc*q.x[2],q.x
        P=pred/float(k0);e=min(.02,.01*bc/abs(P));a1,u1=slope(e);a2,u2=slope(e/2);num=2*a2-a1
        err=abs(num/P-1);assert err<2e-3,(r,s,g,n,bc,num,P);assert abs((2*u2[0]-u1[0])/c-1)<2e-2;worst=max(worst,err);signs.append(P>0);done+=1
        print('r=%.3g s=%.3g gamma=%.3g n=%d beta_c=%.5g  dbeta/dk formula %.7g  followed solutions %.7g'%(r,s,g,n,bc,P,num),flush=True)
    assert all(signs) and len(signs)==24 and kinds==[8,16],kinds;print('ALL OK: %d sets, worst relative difference %.2g, bifurcation forward at all of them'%(done,worst))
if __name__=='__main__': main()
