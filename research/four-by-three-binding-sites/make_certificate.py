"""Search for the facets and for the algebraic witnesses, and write the certificate.

usage: make_certificate.py OUTPUT_FILE
Works modulo a prime. Nothing here is trusted: check.py verifies the output exactly."""
from itertools import combinations,product,permutations
from math import gcd,prod
from fractions import Fraction as F
import json,sys
if len(sys.argv)!=2:raise SystemExit("usage: make_certificate.py OUTPUT_FILE")
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def vec(i,j):
 return tuple(((i==s)-(i==3))*((j==t)-(j==2)) for s,t in product(range(3),range(2)))
P=[vec(i,j) for i in range(4) for j in range(3)]
N=[sub((0,)*6,p) for p in P]
Q=[sub(P[3*i+j],N[3*k+j]) for i,k in combinations(range(4),2) for j in range(3)]
S=[P,N,Q]
def cut(rays,rows):
 # pairs with >=5-1 shared active rows, no other ray on shared zero set
 for h in rows:
  pos=[];neg=[];zero=[]
  for r,b in rays.items():
   d=dot(r,h)
   if d>0:pos.append((r,b,d))
   elif d<0:neg.append((r,b,d))
   else:zero.append((r,b))
  if not neg:continue
  out={r:b*2+1 for r,b in zero}
  for r,b,d in pos:
   out[r]=b*2
   for s,c,e in neg:
    a=b&c
    if a.bit_count()<4 or any(f&a==a for t,f in rays.items() if t!=r and t!=s):continue
    y=tuple(d*x-e*z for x,z in zip(s,r))
    g=gcd(*y)
    out[tuple(u//g for u in y)]=a*2+1
  rays=out
  if len(rays)<6:return {}
 return rays
# P[0] max cone. choose independent differences
def base():
 D=[sub(P[0],p) for p in P[1:]]
 A=[list(map(F,d))+[F(i==j) for j in range(len(D))] for i,d in enumerate(D)]
 for i in range(6):
  k=next(t for t in range(i,len(A)) if A[t][i])
  A[k],A[i]=A[i],A[k]
  A[i]=[x/A[i][i] for x in A[i]]
  for t in range(len(A)):
   if t!=i:A[t]=[x-A[t][i]*y for x,y in zip(A[t],A[i])]
 R=[tuple(int(x*12) for x in c) for c in zip(*(a[6:] for a in A[:6])) if any(c)]
 return cut({r:63^(1<<i) for i,r in enumerate(R)},D)
def trans(r):
 a=[dot(p,r) for p in P]
 for s in permutations(range(4)):
  for t in permutations(range(3)):
   yield tuple(a[3*i+j] for i in s[:3] for j in t[:2])
def rays():
 B=base(); R=set()
 for n in N:
  C=cut(B,[sub(n,x) for x in N])
  if not C:continue
  for q in Q:
   D=cut(C,[sub(q,x) for x in Q])
   for r in D:R.update(trans(tuple(x//gcd(*r) for x in r)))
 return R
def face(r):
 def f(A):
  d=[dot(p,r) for p in A]
  return frozenset(i for i,v in enumerate(d) if v==max(d))
 return tuple(map(f,S))
def lattice(R):
 L={face((0,)*6)}
 for r in R:
  F=face(r)
  L.update([t for f in L if all(x&y for x,y in zip(f,F)) and all(len(x&y)>=3 for x,y in zip(f,F)) for t in [tuple(x&y for x,y in zip(f,F))]])
 return L
def perm(s,t):
 A=[3*i+j for i in s for j in t]
 pairs=list(combinations(range(4),2))
 B=[3*pairs.index(tuple(sorted((s[i],s[k]))))+j for i,k in pairs for j in t]
 return A,A,B
def orb(f):
 for s in permutations(range(4)):
  for t in permutations(range(3)):
   yield tuple(frozenset(p[i] for i in a) for p,a in zip(perm(s,t),f))
def key(f):return tuple(tuple(sorted(x)) for x in f)
def reps(L):
 L=L.copy()
 while L:
  f=min(L,key=key)
  L.difference_update(orb(f))
  yield f
# reduction modulo the four forced exponent differences
def reduce(d,r):
 A=[[F(x) for x in a]+[F(i==j) for j in range(4)] for i,a in enumerate(d)]+[list(r)+[0]*4]
 for i in range(4):
  j=next(j for j in range(6) if any(a[j] for a in A[i:4]))
  k=next(k for k in range(i,4) if A[k][j]);A[i],A[k]=A[k],A[i]
  A[i]=[x/A[i][j] for x in A[i]]
  for t in range(i+1,5):A[t]=[x-A[t][j]*y for x,y in zip(A[t],A[i])]
 return tuple(A[4])
# witnesses
p=1000003
g=[2,3,5,7]
h=[11,13,17]
W=[[1,1,19],[1,1,23],[1,1,29],[31,37,41]]
def coef(I,J):
 return prod(g[i] for i in I)*prod(h[j] for j in J)*prod(W[i][j] for i in I for j in J)%p
def arr(a):
 C=[]
 for I in combinations(range(4),a):
  for j in range(3):
   C.append([coef(I,[j]),coef(set(range(4))-set(I),set(range(3))-{j})])
 return C
C=[arr(a) for a in (1,3,2)]
# fix order N to index by omitted site
C[1].reverse()
C[1]=[C[1][3*i+2-j] for i in range(4) for j in range(3)]
def det(M):
 if not M:return 1
 return sum((-1)**j*v*det([a[:j]+a[j+1:] for a in M[1:]]) for j,v in enumerate(M[0]))%p
def power(x,e):return prod(pow(a,int(b),p) for a,b in zip(x,e))%p
def plus(x,k,t):return tuple(a+k*b for a,b in zip(x,t))
def solve(f):
 d=[];u=[]
 order=sorted(range(3),key=lambda i:len(f[i]))
 for i in order[:2]:
  a=sorted(f[i]);c=[C[i][k] for k in a]
  y=[det([c[t-2],c[t-1]]) for t in range(3)]
  for j in [1,2]:
   d.append(sub(S[i][a[j]],S[i][a[0]]));u.append(y[j]*pow(y[0],-1,p)%p)
 i=order[-1];a=sorted(f[i]);A=[S[i][j] for j in a]
 def coeff(x):
  v=reduce(d,x)
  if not any(v[:6]) and all(k.denominator==1 for k in v):return [-int(k) for k in v[6:]]
 t=next((sub(b,c) for b,c in combinations(A,2) if not any(reduce(d,sub(b,c))[:6]) and not coeff(sub(b,c))), (0,)*6)
 m=next(k for k in range(1,10) if coeff(plus(t,k-1,t)))
 L=coeff(plus(t,m-1,t));z=power(u,L)
 bases=[];terms=[]
 for b in A:
  for j,c in enumerate(bases+[b]):
   for k in range(m):
    v=coeff(plus(sub(b,c),-k,t))
    if v:
     if j==len(bases):bases.append(b)
     terms.append([j,k,v])
     break
   else:continue
   break
 M=[]
 for r in range(len(bases)):
  for s in range(m):
   row=[0]*(len(bases)*m)
   for idx,(j,k,v) in zip(a,terms):
    row[j*m+(s+k)%m]+=C[i][idx][r]*power(u,v)*z**((s+k)//m)
   M.append(row)
 print(key(f),u,m,len(bases),det(M))
 return [key(f),bases,t,L,terms,det(M)]
R=rays();fac={face(r):r for r in R}
out=[[fac[f] for f in reps(set(fac))],[solve(f) for f in reps(lattice(R)-{face((0,)*6)})]]
with open(sys.argv[1],'w') as file:
 file.write('[\n[\n'+',\n'.join(map(json.dumps,out[0]))+'\n],\n[\n'+',\n'.join(map(json.dumps,out[1]))+'\n]\n]\n')
