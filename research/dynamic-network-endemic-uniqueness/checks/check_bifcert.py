# INDEPENDENT CHECKER, gamma = 0: the bifurcation at R0 = 1 is strictly forward for every real n > 1.
# h = u.A1.v/(u.v) (first-order change of the Perron root of A along the solution ray) is computed exactly on the critical set, in Q(sqrt d),
# from the perturbed site equations by the moment recursion of check_nonexist.py; no formula from bifg.py is used.
import sys
if sys.flags.optimize: raise SystemExit('refuse -O')
import random
from exactdata import load,poly,mult
from fractions import Fraction as Fr
class Q2:                                             # a + b sqrt(d)
    d=None
    def __init__(s,a,b=0): s.a,s.b=Fr(a),Fr(b)
    @staticmethod
    def c(x): return x if isinstance(x,Q2) else Q2(x)
    def __add__(s,o): o=Q2.c(o);return Q2(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return Q2(-s.a,-s.b)
    def __sub__(s,o): return s+(-Q2.c(o))
    def __rsub__(s,o): return Q2.c(o)-s
    def __mul__(s,o): o=Q2.c(o);return Q2(s.a*o.a+s.b*o.b*Q2.d,s.a*o.b+s.b*o.a)
    __rmul__=__mul__
    def inv(s): n=s.a*s.a-s.b*s.b*Q2.d;assert n!=0;return Q2(s.a/n,-s.b/n)
    def __truediv__(s,o): return s*Q2.c(o).inv()
    def __rtruediv__(s,o): return Q2.c(o)*s.inv()
    def __pow__(s,k):
        o=Q2(1)
        for _ in range(k): o=o*s
        return o
    def __eq__(s,o): o=Q2.c(o);return s.a==o.a and s.b==o.b
    def sign(s):                                      # exact sign, sqrt(d) > 0
        sg=lambda x:(x>0)-(x<0);A,B=sg(s.a),sg(s.b)
        if A*B>=0: return A or B
        return A*sg(s.a*s.a-s.b*s.b*Q2.d)
o=load('crit.json');C,G=poly(o['C']),poly(o['G']);lam=mult(load('lamx.json')['lam'],False)
S={k:Fr(v) for k,v in G.items()}
for m,l in lam.items():
    assert isinstance(l,Fr)
    for a,v in C.items(): k=tuple(x+y for x,y in zip(a,m));S[k]=S.get(k,0)+l*v
assert min(S.values())>=0 and max(S.values())>0;print('certificate ok: G + lam C has %d positive, %d zero, 0 negative coefficients'%(sum(v>0 for v in S.values()),sum(v==0 for v in S.values())))
def ev(P,x):
    pw=[[1] for _ in x]
    for i in range(4):
        for _ in range(max(k[i] for k in P)): pw[i].append(pw[i][-1]*x[i])
    o={}
    for k,v in P.items(): o[k[3]]=o.get(k[3],0)+v*pw[0][k[0]]*pw[1][k[1]]*pw[2][k[2]]
    t=Q2(0)
    for j,v in o.items(): t=t+pw[3][j]*v
    return t
class Mom:                                            # int e^{-a} prod h_i, h_i' = -rate_i h_i + sum src
    def __init__(q,rate,src,h0): q.r,q.s,q.h,q.m=rate,src,h0,{}
    def __call__(q,*ix):
        ix=tuple(sorted(ix))
        if ix not in q.m:
            v=1
            for i in ix: v*=q.h[i]
            v=Q2(v)
            for t,i in enumerate(ix):
                for j,c in q.s[i]: v=v+c*q(*(ix[:t]+(j,)+ix[t+1:]))
            q.m[ix]=v/(1+sum(q.r[i] for i in ix))
        return q.m[ix]
def point(r,z,b,root):
    s=1+z;co=[0,0,0]
    for k,v in C.items(): co[k[3]]+=v*r**k[0]*z**k[1]*b**k[2]
    Q2.d=co[1]**2-4*co[0]*co[2]
    if Q2.d<=0: return None
    c=Q2(-co[1]/(2*co[2]),Fr(root)/(2*co[2]));assert ev(C,(r,z,b,c))==0
    Y,k=c,Q2(1)                                       # v = (Y,k) = (c,1)
    # states 0:1 1:x0 2:eta 3:Kx0 4:Keta 5:dp 6:dx0 7:deta 8:K dx0 9:K deta ; first order in eps, (Y,k)=eps(c,1)
    br=b*r
    M=Mom([0,r+s,s,s+b,s+b,0,r+s,s,s+b,s+b],[[],[(0,s)],[(1,1)],[(1,1)],[(2,1)],[(3,-br*Y),(4,-br*k)],[(5,s)],[(6,1),(2,-k)],[(6,1)],[(7,1)]],[1,1]+[0]*8)
    F=Fr(s+1)/(s+1+r);R=r/F;L=s+1;w=b/(1+r+s)
    X=lambda *i:Y*M(*i,3)+k*M(*i,4);dX=lambda *i:Y*M(*i,8)+k*M(*i,9)
    b21,b22=b*R*L*M(2,3),b*R*L*M(2,4);m=1/(c*b21+b22)       # second row of A(0)v = v fixes m = n-1
    om=lambda f:w*(s*(m+1)*f()+m*f(1))
    a11,a12,a21,a22=R*om(lambda *i:M(*i,3)),R*om(lambda *i:M(*i,4)),m*b21,m*b22
    assert a11*c+a12==c and a21*c+a22==1
    u=(a21,1-a11);assert u[0]*a12+u[1]*a22==u[1]
    A1=R*(w*(s*(m+1)*m*X(5)+m*X(6)+m*(m-1)*X(1,5))+om(dX))
    A2=m*b*R*(2*k*X(2)+L*(X(7)+(m-1)*X(2,5)+dX(2)))
    return c,m,a11,(u[0]*A1+u[1]*A2)/(u[0]*c+u[1]),u
if __name__=='__main__':
    # Claims, exact on C = 0 (V > 0 is linear in c with positive coefficients; m = positive/(b r V)):
    #  (i)  W = -(z+2)(b+z+2)(r+z+2)(1-a11) V, W the 68-term polynomial in data/bifw.json ; 1-a11 = c a12 > 0
    #  (ii) h (u1 c+u2)/u2 = N G/(Dn W V^2), N, Dn explicit products of positive factors
    # With G > 0 (certificate): h < 0 at every critical point with c > 0, for every m = n-1 > 0.
    W=poly(load('bifw.json')['W']);assert len(W)==68;random.seed(20261224);rq=lambda B:Fr(random.randint(1,2**B),random.randint(1,2**B));n=0;big=0
    while big<12 or n<300:
        B=random.choice([3,6,50]);r,z,b=rq(B),rq(B),rq(B)
        for root in(1,-1):
            q=point(r,z,b,root)
            if q is None: continue
            c,m,a11,h,u=q;V=(2*r*z+4*r+4*z*z+2*z*b+14*z+3*b+12)*c+2*r+4*z+2*b+7;Wv,Gv=ev(W,(r,z,b,c)),ev(G,(r,z,b,c))
            assert m*(b*r*V)==(b+z+2)*(b+r+2*z+3)*(2*r+2*z+3)
            assert Wv==-(z+2)*(b+z+2)*(r+z+2)*(1-a11)*V
            Dn=(2*b+2*z+3)*(b+z+2)*(r+z+2)*(2*b+r+3*z+4)*(b+2*r+3*z+4)*(3*r+3*z+4)*(b+r+2*z+3)*(2*r+2*z+3)
            assert h*(u[0]*c+u[1])/u[1]*Dn*Wv*V*V==Gv
            if c.sign()>0: assert m.sign()>0 and (1-a11).sign()>0 and h.sign()<0;n+=1;big+=B==50
    print('identities (i),(ii) exact at every root tested; h < 0 at all %d critical points with c > 0 (%d with 50-bit parameters)'%(n,big));print('ALL OK')
