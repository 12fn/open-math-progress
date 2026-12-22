"""Self-contained check (standard library only) that the fiber recorded in
certificates/fiber_certificate.json (or the file given as argument) has deg(w) distinct, nondegenerate points over an algebraic closure
of F_p.  Point number t (a root of w) is w_ij = x_k(t).  No solver output is trusted:
  * w is squarefree, so it has deg(w) distinct roots
  * every equation of the fixed-assignment system vanishes modulo w
  * some x_ij(t), or their sum, equals c*t + const with c != 0, so the points differ
  * the 12x12 Jacobian (rows, all but one column, interior) is invertible modulo w
p is confirmed prime by trial division.
Written by the AI referee, not reviewed by anyone else. The proof is in second-proof.md."""
import json, sys, os
if not __debug__: raise SystemExit("run without -O: the checks are assertions")
from itertools import combinations
from math import prod
D=json.load(open(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),"certificates","fiber_certificate.json")))
p,g,h,r,c,y,w,X=(D[k] for k in ("p","g","h","r","c","y","w","x"))
assert p>2 and all(p%q for q in range(2,int(p**.5)+2)); n=len(w)-1; assert w[-1]==1
n1,n2=len(g),len(h); R,C=range(n1),range(n2)
assert len(set(g))==n1 and len(set(h))==n2 and all(v%p for v in g+h+r+c)
assert prod(r)%p==prod(c)%p
u=[a*b%p for a,b in zip(g,r)]; v=[a*b%p for a,b in zip(h,c)]
assert len(set(u))==n1 and len(set(v))==n2
B=10                                    # bytes per slot: 2*30+11 bits < 80
pack=lambda a:int.from_bytes(b"".join(z.to_bytes(B,"little") for z in a),"little")
def unpack(z,k): s=z.to_bytes(B*k+B,"little"); return [int.from_bytes(s[B*i:B*i+B],"little")%p for i in range(k)]
def raw(a,b): return unpack(pack(a)*pack(b),len(a)+len(b)-1) if a and b else [0]
rev=w[::-1]; inv=[1]                    # inverse power series of reversed w
while len(inv)<n+1:
    k=2*len(inv); t=raw(rev[:k],inv)[:k]; t=[(-z)%p for z in t]; t[0]=(t[0]+2)%p; inv=raw(inv,t)[:k]
def red(a):
    if len(a)<=n: return a+[0]*(n-len(a))
    k=len(a)-n; q=raw(a[::-1][:k],inv[:k])[:k][::-1]; b=raw(q,w)
    out=[(s-t)%p for s,t in zip(a,b)]; assert not any(out[n:]); return out[:n]
mul=lambda a,b:red(raw(a,b))
def lin(terms):
    o=[0]*n
    for k,a in terms:
        for i,z in enumerate(a): o[i]+=k*z
    return [z%p for z in o]
one=[1]+[0]*(n-1); const=lambda k:[k%p]+[0]*(n-1)
def strip(a):
    while a and not a[-1]: a.pop()
    return a
def inverse(a):                         # extended Euclid; None if not a unit mod w
    r0,r1,s0,s1=w[:],strip(a[:]),[],[1]
    while r1:
        q=[0]*(len(r0)-len(r1)+1); iv=pow(r1[-1],-1,p); r2=r0[:]
        while len(r2)>=len(r1):
            f=r2[-1]*iv%p; k=len(r2)-len(r1); q[k]=f
            for i,z in enumerate(r1): r2[i+k]=(r2[i+k]-f*z)%p
            strip(r2)
            if not r2: break
        t=raw(q,s1); m=max(len(t),len(s0)); s2=[((s0[i] if i<len(s0) else 0)-(t[i] if i<len(t) else 0))%p for i in range(m)]
        r0,r1,s0,s1=r1,r2,s1,strip(s2)
    if len(r0)!=1: return None
    k=pow(r0[0],-1,p); return red([z*k%p for z in s0])
assert inverse([i*z%p for i,z in enumerate(w)][1:]) is not None; print("w squarefree, degree",n)
X=[red(a) for a in X]; x=lambda i,j:X[n2*i+j]; assert len(X)==n1*n2
def mprod(L):
    o=one
    for a in L: o=mul(o,a)
    return o
eqs=[([(1,[(i,j) for j in C])],r[i]) for i in R]+[([(1,[(i,j) for i in R])],c[j]) for j in C]
for a in range(1,n1):
    for b in range(1,n2):
        eqs.append(([(prod(g[i] for i in I)*prod(h[j] for j in J)%p,[(i,j) for i in I for j in J])
             for I in combinations(R,a) for J in combinations(C,b)],y[a-1][b-1]))
for T,rhs in eqs: assert lin([(k,mprod([x(*m) for m in M])) for k,M in T])==const(rhs)
print(len(eqs),"equations vanish mod w")
assert any(s[1] and not any(s[2:]) for s in X+[lin([(1,a) for a in X])]); print("points distinct")
use=eqs[:n1+n2-1]+eqs[n1+n2:]; V=[(i,j) for i in R for j in C]; assert len(use)==len(V)
J=[[lin([(k,mprod([x(*m) for m in M if m!=q])) for k,M in T if q in M]) for q in V] for T,_ in use]
for k in range(len(V)):                 # Gaussian elimination over F_p[t]/w
    for i in range(k,len(V)):
        iv=inverse(J[i][k])
        if iv: break
    else: raise SystemExit("no unit pivot: test inconclusive")
    J[k],J[i]=J[i],J[k]
    for i in range(k+1,len(V)):
        f=mul(J[i][k],iv)
        if any(f): J[i]=J[i][:k+1]+[lin([(1,J[i][l]),(p-1,mul(f,J[k][l]))]) for l in range(k+1,len(V))]
print("Jacobian invertible at every point")
print("PASS:",n,"distinct nondegenerate points in one assignment")
