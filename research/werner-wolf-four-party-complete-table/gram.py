"""Equal splitting of Gram entries with coincident monomials."""
from itertools import combinations
from explore import tensor
from groups import even, image, swap
from fractions import Fraction as Q

def gram(N,upper):
    t=tensor(N)
    side=[[x for x in range(16) if x.bit_count()%2==k] for k in range(2)]
    v=sum(side,[])
    D={}
    for i,j in combinations(range(16),2):
        if i//8==j//8:
            x,y=v[i],v[j]
            D.setdefault((x&y,x|y),[]).append((i,j))
    G=[[0]*16 for _ in v]
    for i in range(16): G[i][i]=upper-1
    for L in D.values():
        c=Q(-sum(t[even(v[i])]*t[even(v[j])] for i,j in L),len(L))
        for i,j in L:G[i][j]=G[j][i]=c
    return G,v,list(D.values())

def psd(A):
    if not A:return True
    a=A[0][0]
    if a<0:return False
    if a==0:
        return not any(A[0]) and psd([r[1:] for r in A[1:]])
    return psd([[A[i][j]-Q(A[i][0]*A[0][j],a) for j in range(1,len(A))] for i in range(1,len(A))])

if __name__=='__main__':
    for N,u in [(27,3),(300,4),(301,Q(25,9)),(857,2),(25,3),(3,Q(25,9)),(15,2),(23,5),(24,4),(60,2),(831,4),(854,4),(6014,8)]:
        print(N,[psd(gram(image(N,swap(i,4)),u)[0]) for i in range(5)])
        if N in (301,857):
            G,v,L=gram(N,u)
            print(v)
            for i,r in enumerate(G):print(' '.join(f'{float(x):3.0f}' for x in r[8*(i//8):8*(i//8)+8]))
