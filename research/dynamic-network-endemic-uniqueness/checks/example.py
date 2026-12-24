# The worked example of README.md: n = 2 sites, no recovery, mu = 1, sigma = 1, rho = 6, so F = 1/2 and rho F = 3 > sigma+mu = 2.
# Everything is computed from the definition of the model (proof.md section 0), not from the theorems or the matrix form.
# One site of a susceptible host of age a: x0 free, x1 / x2 with a susceptible / infectious partner, x' = V x, x(0) = (1,0,0), p = x0+x1+x2.
# <x_i x_j> = int e^{-a} x_i x_j da is entry (i,j) of the solution M of  M - V M - M V^T = e0 e0^T.  Steady states: the pairs (F+, k), k = beta L, with
#   (I)  <x0 p> = F - F+     and     (II)  k = beta <x1 x2> / <x1 p>.        Infected fraction of the population: 1 - <p^2>.
# usage: example.py            prints the table, asserts its numbers
#        example.py FILE.svg   also writes the picture
import sys
if sys.flags.optimize: raise SystemExit('refuse -O')
import numpy as np
from scipy.optimize import brentq
RHO,SIG=6.,1.;s=SIG+1;F=(-(s+1)+((s+1)**2+4*RHO*(s+1))**.5)/(2*RHO);assert abs(F-.5)<1e-15
I3=np.eye(3)
def V(Fp,k,b): return np.array([[-RHO*F,s,s],[RHO*(F-Fp),-(s+k),0],[RHO*Fp,k,-(s+b)]])
def op(v): return np.kron(v,I3)+np.kron(I3,v)
def moments(Fp,k,b):
    e=np.zeros(9);e[0]=1;M=np.linalg.solve(np.eye(9)-op(V(Fp,k,b)),e).reshape(3,3);assert np.isfinite(M).all() and abs(M-M.T).max()<1e-13;return M
def sides(Fp,k,b):                       # right side minus left side of (I), scaled right/left of (II), infected fraction
    M=moments(Fp,k,b);return F-M[0].sum()-Fp,b*M[1,2]/M[1].sum(),1-M.sum()
def R0(b):                               # spectral radius of the derivative of the map (F+,L) -> (F-<x0 p>, <x1x2>/<x1p>) at 0, exact derivative of M
    A=np.eye(9)-op(V(0,0,b));e=np.zeros(9);e[0]=1;m=np.linalg.solve(A,e);J=np.zeros((2,2))
    for j,dV in enumerate([RHO*np.array([[0,0,0],[-1,0,0],[1,0,0.]]),b*np.array([[0,0,0],[0,-1,0],[0,1,0.]])]):
        d=np.linalg.solve(A,op(dV)@m).reshape(3,3);J[:,j]=-d[0].sum(),d[1,2]/m.reshape(3,3)[1].sum()
    return max(abs(np.linalg.eigvals(J)))
def on1(C,b):                            # the point of curve (I) on the ray k = C Y, Y = F+/F-: scan for ALL roots in Y, none or one is accepted
    f=lambda t:sides(F*np.exp(t)/(1+np.exp(t)),C*np.exp(t),b)[0]
    T=np.linspace(-14,10,49);v=[f(t) for t in T];c=[i for i in range(48) if v[i]>0>=v[i+1] or v[i]<=0<v[i+1]];assert len(c)<=1,('curve (I) met twice',C,b)
    return None if not c else np.exp(brentq(f,T[c[0]],T[c[0]+1],xtol=1e-13))
def rays(b,num=121):                     # points of curve (I), with log of right/left side of (II)
    o=[]
    for C in np.geomspace(1e-3,1e4,num):
        Y=on1(C,b)
        if Y is not None: r=sides(F*Y/(1+Y),C*Y,b);assert r[1]>0;o.append((C,Y,np.log(r[1]/(C*Y))))
    return o
def solve(b):                            # all steady states found on the curve; returns the list
    o=rays(b);assert len(o)>=40,len(o);sol=[]
    for (c,_,u),(d,_,v) in zip(o,o[1:]):
        if (u>0)!=(v>0):
            g=lambda lc:(lambda C:(lambda Y:np.log(sides(F*Y/(1+Y),C*Y,b)[1]/(C*Y)))(on1(C,b)))(np.exp(lc))
            C=np.exp(brentq(g,np.log(c),np.log(d),xtol=1e-12));Y=on1(C,b);Fp,k=F*Y/(1+Y),C*Y;r=sides(Fp,k,b);assert abs(r[0])<1e-10 and abs(r[1]/k-1)<1e-9;sol.append((Fp,k,r[2]))
    return sol
bc=brentq(lambda b:R0(b)-1,.1,20,xtol=1e-13)
B0=4.
if __name__=='__main__':
    print('F = %.6f, critical beta (R0 = 1) = %.6f'%(F,bc));tab=[];cnt=[0,0]
    for b in [.5,1,.95*bc,1.05*bc,2,3,B0,6,10,30]:
        q=solve(b);r=R0(b);assert len(q)==int(r>1),(b,r,q);cnt[int(r>1)]+=1
        print('beta = %7.4f  R0 = %.5f  steady states with infection: %d'%(b,r,len(q))+('' if not q else '   F+ = %.6f  L = %.6f  infected fraction = %.6f'%(q[0][0],q[0][1]/b,q[0][2])));tab.append((b,r,q))
    assert min(cnt)>=2,cnt
    # a third route: the whole population, all host types, started with 30 % infected and integrated in time (sim.py)
    from sim import sim
    f0,Fp,_,L,I,drift,_=sim(2,RHO,SIG,1.,B0,0.,T=400);q=solve(B0)[0];d=max(abs(Fp-q[0]),abs(L-q[1]/B0),abs(I-q[2]));assert d<1e-8 and drift<1e-9
    print('beta = 4: the population model run to rest agrees with the steady state above, largest difference %.1e'%d)
    known={B0:(1.57864,.167031,.110397,.440644),2:(1.10722,.042950,.035299,.115152),10:(2.11809,.250607,.103415,.644740)}   # printed in README.md
    for b,r,q in tab:
        if b in known: w=known.pop(b);assert max(abs(r-w[0])/10,abs(q[0][0]-w[1]),abs(q[0][1]/b-w[2]),abs(q[0][2]-w[3]))<=1e-6,(b,r,q)
    assert not known
    if len(sys.argv)>1:
        W=np.unique(np.r_[bc*(1+np.geomspace(1e-3,8,45)),B0]);A=[(1.,0.)]+[(R0(b),solve(b)[0][2]) for b in W];A=np.array(A);assert (np.diff(A,axis=0)>0).all()
        c1=np.array([(F*Y/(1+Y),C*Y) for C,Y,_ in rays(B0,241)]);c2=[]
        for Fp in np.linspace(1e-6,.4999,120):      # curve (II) at fixed F+: scan for all k
            f=lambda t:sides(Fp,np.exp(t),B0)[1]*np.exp(-t)-1
            T=np.linspace(-16,6,45);v=[f(t) for t in T];i=[j for j in range(44) if (v[j]>0)!=(v[j+1]>0)];assert len(i)<=1
            if i: c2.append((Fp,np.exp(brentq(f,T[i[0]],T[i[0]+1],xtol=1e-12))))
        c2=np.array(c2);assert len(c2)>=100;q=solve(B0)[0]
        o=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 400" font-family="Helvetica,Arial,sans-serif" font-size="13" role="img" aria-label="Left: infected fraction against R0, zero up to 1 and rising after it. Right: two curves that cross once.">',
           '<rect width="860" height="400" fill="#ffffff"/>','<!-- written by checks/example.py; n = 2, mu = 1, sigma = 1, rho = 6, no recovery -->']
        def panel(x0,xr,yr,xt,yt,xl,yl,title):
            X=lambda x:x0+(x-xr[0])/(xr[1]-xr[0])*330;Y=lambda y:330-(y-yr[0])/(yr[1]-yr[0])*270
            o.append('<text x="%d" y="36" font-size="15" fill="#222">%s</text>'%(x0,title))
            for t in xt: o.append('<path d="M%.1f 330v-270" stroke="#e8e8e8"/><text x="%.1f" y="348" text-anchor="middle" fill="#444">%g</text>'%(X(t),X(t),t))
            for t in yt: o.append('<path d="M%d %.1fh330" stroke="#e8e8e8"/><text x="%d" y="%.1f" text-anchor="end" fill="#444">%g</text>'%(x0,Y(t),x0-6,Y(t)+4,t))
            o.append('<path d="M%d 60V330H%d" fill="none" stroke="#444"/><text x="%d" y="372" text-anchor="middle" fill="#222">%s</text><text transform="translate(%d 195) rotate(-90)" text-anchor="middle" fill="#222">%s</text>'%(x0,x0+330,x0+165,xl,x0-38,yl))
            return X,Y
        def line(P,X,Y,col,extra=''): o.append('<path d="M'+'L'.join('%.1f %.1f'%(X(a),Y(b)) for a,b in P)+'" fill="none" stroke="%s" stroke-width="2.5" %s/>'%(col,extra))
        X,Y=panel(60,(.6,2.4),(0,.8),[.75,1,1.25,1.5,1.75,2,2.25],[0,.2,.4,.6,.8],'threshold number R0','infected fraction at rest','One steady level above R0 = 1 (n = 2)')
        line([(.6,0),(2.4,0)],X,Y,'#1b6ca8');line([a for a in A if a[0]<=2.4],X,Y,'#c0392b')
        b4=[a for a in A if abs(a[0]-R0(B0))<1e-9][0];o.append('<circle cx="%.1f" cy="%.1f" r="5" fill="#222"/><text x="%.1f" y="%.1f" fill="#222">beta = 4</text>'%(X(b4[0]),Y(b4[1]),X(b4[0])+9,Y(b4[1])+14))
        o.append('<text x="%.1f" y="%.1f" fill="#1b6ca8">no infection</text>'%(X(1.72),Y(0)-8))
        X,Y=panel(500,(0,.4),(0,1.5),[0,.1,.2,.3,.4],[0,.5,1,1.5],'F+ (free sites of infected hosts)','k = beta L','The two conditions at beta = 4 meet once')
        line([a for a in c1 if a[1]<=1.5 and a[0]<=.4],X,Y,'#7b3fa0');line([a for a in c2 if a[1]<=1.5 and a[0]<=.4],X,Y,'#2e8b57')
        o.append('<circle cx="%.1f" cy="%.1f" r="5" fill="#222"/>'%(X(q[0]),Y(q[1])));o.append('<text x="%.1f" y="%.1f" fill="#7b3fa0">condition (I)</text>'%(X(.215),Y(1.3)));o.append('<text x="%.1f" y="%.1f" fill="#2e8b57">condition (II)</text></svg>'%(X(.28),Y(.42)))
        open(sys.argv[1],'w').write('\n'.join(o)+'\n');print('picture written: %d points on the branch, %d and %d points on the two curves'%(len(A),len(c1),len(c2)))
    print('ALL OK')
