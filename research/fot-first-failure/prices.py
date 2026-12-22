from itertools import product
from fractions import Fraction as Q

def dot(a,b):
 return sum(x*y for x,y in zip(a,b))

def lp(D,C,b,L,exact=False):
 # min L*w such that u*w >=1 all u*D>b, u<=C. solve dual max sum z_u s.t. U z<= L
 n=len(C)
 A=[tuple(u) for u in product(*(range(x+1) for x in C)) if b<dot(u,D)<=b+next((d for d,x in zip(D,u) if x),0)]
 m=len(A)
 M=[list(row)+[int(i==j) for j in range(n)]+[l] for i,(row,l) in enumerate(zip(zip(*A),L))]
 M.append([-1]*m+[0]*(n+1))
 if exact: M=[list(map(Q,row)) for row in M]
 eps=0 if exact else 1e-8
 basis=list(range(m,m+n))
 while True:
  j=next((j for j,x in enumerate(M[-1][:-1]) if x< -eps),None)
  if j==None: break
  i=min((M[i][-1]/row[j],basis[i],i) for i,row in enumerate(M[:-1]) if row[j]>eps)[2]
  basis[i]=j
  M[i]=[x/M[i][j] for x in M[i]]
  for k in range(n+1):
   if k!=i and M[k][j]: M[k]=[x-M[k][j]*y for x,y in zip(M[k],M[i])]
 return M[-1][-1],M[-1][m:-1],[(A[j],M[i][-1]) for i,j in enumerate(basis) if j<m]

