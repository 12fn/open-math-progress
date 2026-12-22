from sympy import *
x,h=symbols('x h',positive=True)  # x=1/e
O=12
def tr(z): 
    p=Poly(expand(z),x); return sum(c*x**m[0] for m,c in p.terms() if m[0]<=O)
def inv(z): # 1/z for z=1+O(x)
    n=tr(1-z); s=Integer(1);t=Integer(1)
    for _ in range(O):
        t=tr(t*n); s+=t
        if t==0: break
    return tr(s)
def xp(U,hh2,hhU=None,K=7):
    """given U = x*u (series, const>0), return v with p = x*v ; r_k=x*v_k. h passed as symbol"""
    c=U.subs(x,0); v=Integer(0)
    for k in range(K-1,-1,-1):
        den=tr((U+(2*k+2)*hh2*x+(k+2)*x**2*v)/c); v=tr((1-k*hh2**2)/c*inv(den))
    return v
def run(G):
    U=Integer(1)
    for j in range(G-1): U=tr(U+1+x**2*xp(U,h))
    est=xp(U,h)         # p=x*est ; sqrtG*p
    # pooled: s = sqrtG/x, H=h/sqrtG ; scale: p_H(s)=x/sqrtG * w
    # r_k recursion: r=(1-kH^2)/(s+(2k+2)H+(k+2)r'); put r = x/sqrtG*w: w=(1-k h^2/G)/(1+(2k+2)h x/G+(k+2)x^2 w'/G)
    w=Integer(0)
    for k in range(6,-1,-1): w=tr((1-k*h**2/G)*inv(1+(2*k+2)*h*x/G+(k+2)*x**2*w/G))
    # R=(s+p_H)/(s+sqrtG p) = (1+x^2 w/G)/(1+x^2 est)
    r=tr((1+x**2*w/G)*inv(1+x**2*est)-1)
    p=Poly(r,x); return [(m[0],factor(c)) for m,c in reversed(p.terms())][:4]
for G in (1,2,3,4,5,6):
    H=sum(Rational(1,i) for i in range(1,G)); print(G,run(G),'pred',(H+Rational(2,G)-2)/G**2)
