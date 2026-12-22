import sys, numpy as np, random, time
from itertools import combinations, permutations
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def inv(s):
    t=[0]*len(s)
    for i,x in enumerate(s): t[x-1]=i+1
    return tuple(t)
C={}
def setup(n):
    if n in C: return C[n]
    E={}
    for k,(i,j) in enumerate(combinations(range(n),2)): E[i,j]=E[j,i]=k
    r=[];c=[];v=[];m=0
    for i,j,k in combinations(range(n),3):
        for x,y,z in((i,j,k),(i,k,j),(j,k,i)):
            r+=[m]*3;c+=[E[x,y],E[x,z],E[y,z]];v+=[1,-1,-1];m+=1
    C[n]=(E,r,c,v,m); return C[n]
def kvec(s,E,ne):
    a=np.zeros(ne)
    for i,j in combinations(range(len(s)),2):
        if s[i]>s[j]: a[E[i,j]]+=1
    return a
def tvec(s,E,ne,pos=False):
    a=np.zeros(ne); n=len(s)
    for i in range(n):
        lo,hi=sorted((i+1,s[i]))
        for j in range(n):
            if j!=i and lo<=(j+1 if pos else s[j])<=hi: a[E[i,j]]+=1
    return a
def ratio(s,mode):  # sup K/F over metrics
    n=len(s);E,r,c,v,m=setup(n);ne=n*(n-1)//2
    k=kvec(s,E,ne)
    f={'slot':lambda:tvec(s,E,ne),'box':lambda:(tvec(s,E,ne)+tvec(s,E,ne,True))/2,
       'fix':lambda:(tvec(s,E,ne)+tvec(inv(s),E,ne))/2}[mode]()
    # max kD - fD ratio: normalise fD=1, maximise kD
    A=coo_matrix((v,(r,c)),shape=(m,ne))
    res=linprog(-k,A_ub=A,b_ub=np.zeros(m),A_eq=f[None,:],b_eq=[1],bounds=(0,None),method='highs')
    if res.status==3: return np.inf,None
    return -res.fun,res.x
if __name__=='__main__':
    for mode in('slot','box','fix'):
        for n in range(3,7):
            best=(0,)
            for s in permutations(range(1,n+1)):
                if s==tuple(range(1,n+1)): continue
                q,_=ratio(s,mode)
                if q>best[0]+1e-9: best=(q,s)
            print(mode,n,best,flush=True)
