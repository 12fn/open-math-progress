"""Realization theorem small cases (forms built from planar diagrams of pretzels, own code)."""
from t3 import *
def pret(p,q,u):   # two disks, three odd-twist bands; Seifert matrix, orientable genus 1 surface
    return [[(p+q)//2,-(q+1)//2],[-(q-1)//2,(q+u)//2]]
def dsum(*M):
    n=sum(map(len,M));A=[[0]*n for _ in range(n)];o=0
    for m in M:
        for i,r in enumerate(m):
            for j,x in enumerate(r):A[o+i][o+j]=x
        o+=len(m)
    return A
def sg(V):p,n,z=inertia(sym(V));return p-n,z
def null3(V):
    H=[[x%3 for x in r] for r in sym(V)];n=len(H);rk=0
    for c in range(n):
        z=next((i for i in range(rk,n) if H[i][c]),None)
        if z is None:continue
        H[rk],H[z]=H[z],H[rk];iv=H[rk][c]
        H[rk]=[x*iv%3 for x in H[rk]]
        for i in range(n):
            if i!=rk and H[i][c]:H[i]=[(x-H[i][c]*y)%3 for x,y in zip(H[i],H[rk])]
        rk+=1
    return n-rk
neg=lambda M:[[-x for x in r] for r in M]
P_=neg(pret(3,3,3));J_=pret(3,-3,3);D_=[[-1,1],[0,0]]
print('unimodular skew',[bdet([[V[i][j]-V[j][i] for j in range(2)] for i in range(2)]) for V in (P_,J_,D_)],'D Alexander trivial',poly_ok(D_,1),'J',[valex(J_,t) for t in(2,3)],'sig P,J,D',sg(P_),sg(J_),sg(D_))
bad=0;cnt=0
for r in range(2,6):
  for a in range(0,4):
    for b in range(a,4):
      for c in range(a,5):
        for m in(3,6):
            V=dsum(*([[[-m]]]*(r-1)+[P_]*a+[J_]*(b-a)+[D_]*(c-a)))
            g=(len(V)+1-r)//2;s,z=sg(V);cnt+=1
            lo=-(-(abs(s)+z+1-r)//2);loZ=-(-(null3(V)+1-r)//2);up=g-(c-a)
            if (lo,loZ,up)!=(a,b,b):bad+=1;print(r,a,b,c,m,lo,loZ,up)
print('realization cases',cnt,'bad',bad)
# m not multiple of 3 -> mod-3 test should drop (hypothesis is used)
V=dsum([[-2]],J_);print('m=2 mod-3 bound for gZ:',(null3(V)-1)/2)
# pretzel P(-3,-3,-3), P(1,1,2m-1) tau=-sigma/2=1 needs signature -2
for m in(1,2,3,6):print(m,sg(neg(pret(1,1,2*m-1))),abs(bdet(sym(pret(1,1,2*m-1)))))
for r in(2,3,4,5):
    V=dsum(*([[[-2]]]*(r-1)+[J_]*2));print('linking size 2, b=2, r',r,'mod-3 bound',-(-(null3(V)+1-r)//2))
