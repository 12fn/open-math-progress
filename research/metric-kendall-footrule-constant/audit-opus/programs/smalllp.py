# For every permutation of n items: the exact worst K/R over ALL metrics is one LP (maximise K, sum|b|<=1, triangle inequalities). mode full = all triangles, chain = only the two short sides on decreasing triples.
import itertools,sys,numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def run(n,rel,mode):
    P=[(i,j) for i in range(n) for j in range(i+1,n)] if mode=='full' else [(i,j) for i in range(n) for j in range(n) if rel(i,j)]
    ix={e:k for k,e in enumerate(P)};m=len(P)
    if not any(rel(i,j) for i,j in ix):return 0.
    r=[];rhs=[];g=lambda i,j:ix[(i,j)] if (i,j) in ix else ix[(j,i)]
    if mode=='full':
        for a,b,c in itertools.combinations(range(n),3):
            for x,y,z in((a,b,c),(a,c,b),(b,c,a)):r.append({g(x,y):1,g(x,z):-1,g(y,z):-1});rhs.append(0)
    else:
        for a in range(n):
            for b in range(n):
                if rel(a,b):
                    for c in range(n):
                        if rel(b,c):r+=[{g(a,b):1,g(a,c):-1,g(b,c):-1},{g(b,c):1,g(a,b):-1,g(a,c):-1}];rhs+=[0,0]
    B=[{} for _ in range(n)];cost=np.zeros(m+n)
    for (i,j),k in ix.items():
        if rel(i,j):B[i][k]=1;B[j][k]=-1;cost[k]=-1
    for i in range(n):
        r.append({**B[i],m+i:-1});r.append({**{k:-v for k,v in B[i].items()},m+i:-1});rhs+=[0,0]
    r.append({m+i:1 for i in range(n)});rhs.append(1)
    R,C,V=zip(*((i,k,v) for i,row in enumerate(r) for k,v in row.items()))
    s=linprog(cost,A_ub=coo_matrix((V,(R,C)),shape=(len(r),m+n)),b_ub=rhs,method='highs')
    if s.status==3:return float('inf')
    assert s.status==0,s.message
    return -s.fun
if __name__=='__main__':
    n=int(sys.argv[1]);mode=sys.argv[2]
    if len(sys.argv)<4:
        best=(0,);seen=0
        for s in itertools.permutations(range(n)):
            inv=tuple(np.argsort(s)); 
            if inv<s:continue
            v=run(n,lambda i,j:i<j and s[i]>s[j],mode);seen+=1
            if v>best[0]+1e-9:best=(v,s)
        print('n',n,mode,'permutations up to inversion',seen,'worst K/R',best,flush=True)
    else:
        import random
        from steps import poset
        R=random.Random(5);b=0
        for it in range(int(sys.argv[3])):
            k=R.randrange(5,n+1);lt=poset(it%3,k,R);v=run(k,lambda i,j:lt[i][j],'chain');b=max(b,v)
        print('random posets up to',n,'worst K/R',b)
