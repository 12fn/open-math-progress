"""Exact certificate: the sequence c_n = a_{n+1}^2 - a_n a_{n+2} is NOT positive definite for one f in U.
X = c (z-a)(z-b)/((1-a'z)(1-b'z)), a=(24-5i)/25, b=(15-19i)/25, X(1)=1, P = 1-wz+z int_0^z X, w = 1+int_0^1 X, f = z/P.
Complex balls: midpoint = Gaussian integers / 2^B, radius = integer / 2^B. Only integer arithmetic is used in the certificate."""
from fractions import Fraction as Fr
from math import isqrt
B=400; S=1<<B
V=[[444,0],[-131,-125],[-35,-65],[-88,30],[-123,-23],[-77,-75],[-14,-89],[47,-70],[86,-14],[76,58],[15,104],[-64,94],[-118,31],[-115,-57],[-50,-122],[45,-126],[120,-63],[132,35],[74,117],[-26,138],[-114,85],[-142,-14],[-96,-105],[1,-141],[95,-101],[137,-10],[106,85],[21,132],[-72,111],[-123,35],[-110,-52],[-45,-105],[34,-99],[85,-43],[82,30],[33,78],[-31,84],[-89,59],[-125,-1],[-81,-46],[-46,58],[-153,98],[436,84]]    # integer vector, (real, imaginary) parts
def rnd(q): return (q.numerator*S)//q.denominator
class Ball:
    __slots__=('x','y','r')
    def __init__(s,x,y,r): s.x,s.y,s.r=x,y,r
    @staticmethod
    def of(re,im=0): return Ball(rnd(Fr(re)),rnd(Fr(im)),2)
    def __add__(s,o): return Ball(s.x+o.x,s.y+o.y,s.r+o.r)
    def __sub__(s,o): return Ball(s.x-o.x,s.y-o.y,s.r+o.r)
    def ab(s): return isqrt(s.x*s.x+s.y*s.y)+1
    def __mul__(s,o):
        x=s.x*o.x-s.y*o.y; y=s.x*o.y+s.y*o.x
        e=s.ab()*o.r+o.ab()*s.r+s.r*o.r
        return Ball(x>>B,y>>B,(e>>B)+4)
    def conj(s): return Ball(s.x,-s.y,s.r)
def main():
    a=(Fr(24,25),Fr(-5,25)); b=(Fr(15,25),Fr(-19,25))
    mul=lambda p,q:(p[0]*q[0]-p[1]*q[1],p[0]*q[1]+p[1]*q[0]); cj=lambda p:(p[0],-p[1])
    def div(p,q): n=q[0]**2+q[1]**2; t=mul(p,cj(q)); return (t[0]/n,t[1]/n)
    one=(Fr(1),Fr(0)); sub=lambda p,q:(p[0]-q[0],p[1]-q[1]); add=lambda p,q:(p[0]+q[0],p[1]+q[1])
    c=mul(div(sub(one,cj(a)),sub(one,a)),div(sub(one,cj(b)),sub(one,b)))
    assert c[0]**2+c[1]**2==1 and a[0]**2+a[1]**2<1 and b[0]**2+b[1]**2<1
    # partial fractions: with A=1/a', B1=1/b' (A' = conj): X = c (z-a)(z-b)/((1-a'z)(1-b'z)) = k0 + ka/(1-a'z) + kb/(1-b'z)
    ia,ib=div(one,cj(a)),div(one,cj(b))
    ka=div(mul(c,mul(sub(ia,a),sub(ia,b))),sub(one,mul(cj(b),ia))); kb=div(mul(c,mul(sub(ib,a),sub(ib,b))),sub(one,mul(cj(a),ib)))
    k0=div(c,mul(cj(a),cj(b)))
    assert add(add(k0,ka),kb)==mul(c,mul(a,b))                 # value at z=0
    for t in (Fr(1),Fr(2)):                                    # and at two more points: identity of rational functions with numerators of degree 2
        T=(t,Fr(0)); den=lambda u:sub(one,mul(cj(u),T))
        assert add(k0,add(div(ka,den(a)),div(kb,den(b))))==div(mul(c,mul(sub(T,a),sub(T,b))),mul(den(a),den(b)))
    K=12000; X=[]; zero=Ball(0,0,0); ta,tb=Ball.of(*ka),Ball.of(*kb); ba,bb=Ball.of(*cj(a)),Ball.of(*cj(b))
    for k in range(K):
        X.append(ta+tb+(Ball.of(*k0) if k==0 else zero)); ta=ta*ba; tb=tb*bb
    # tail: |X_k| <= (|ka|+|kb|) rho^k for k>=1
    rho=Fr(981,1000); assert a[0]**2+a[1]**2<rho**2 and b[0]**2+b[1]**2<rho**2 and 981**100*100<15*1000**100
    kk=abs(ka[0])+abs(ka[1])+abs(kb[0])+abs(kb[1]); tail=kk*Fr(15,100)**(K//100)/(1-rho)
    w=Ball.of(1)
    for k in range(K):
        t=X[k]; d=k+1; w=w+Ball(t.x//d,t.y//d,t.r//d+2)
    w.r+=rnd(tail)+2
    print('w = %.15f %+.15f i, radius < 2^%d'%(Fr(w.x,S),Fr(w.y,S),w.r.bit_length()-B))
    M=43
    pc=[Ball.of(1),Ball(-w.x,-w.y,w.r)]+[Ball(X[k].x//(k+1),X[k].y//(k+1),X[k].r//(k+1)+2) for k in range(M+2)]
    h=[Ball.of(1)]
    for k in range(1,M+2):
        t=zero
        for i in range(1,k+1): t=t-pc[i]*h[k-i]
        h.append(t)
    A=[zero]+h
    C=[A[n+1]*A[n+1]-A[n]*A[n+2] for n in range(M)]
    assert M==len(V)
    val=0; rad=0; q=0                                           # sum_{i,j} conj(v_i) c_{i-j} v_j, c_{-n}=conj c_n
    nv=sum(x*x+y*y for x,y in V)
    for i in range(M):
        for j in range(M):
            cc=C[i-j] if i>=j else C[j-i].conj()
            (x1,y1),(x2,y2)=V[i],V[j]; re=x1*x2+y1*y2; im=x1*y2-y1*x2
            val+=cc.x*re-cc.y*im; rad+=cc.r*(abs(re)+abs(im))
    up=Fr(val+rad,S*nv); print('size',M,'quotient v*Tv/v*v <=',float(up),' error radius',float(Fr(rad,S*nv)))
    assert up<0
    print('max |c_n|, n>=1:',max(float(Fr(C[n].x**2+C[n].y**2,S*S))**.5 for n in range(1,M)))
    print('CERTIFIED: the matrix of size 43 is not positive semidefinite')
main()
