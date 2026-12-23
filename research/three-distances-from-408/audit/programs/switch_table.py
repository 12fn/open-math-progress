# section 3 table: the six equalities, minimal merging, compatibility with distinct windows
from collections import Counter
A=[3,6,9,0,7,10,1,4,11,2,5,8]
L=[list(range(12)),[0,1,2,1,3,0,2,1,3,0,3,2],[0,1,2,2,0,3,0,3,1,1,2,3]]
R=[[0,1,2,0,3,4,1,3,5,2,4,5],[0,1,2,3,1,2,3,0,2,3,0,1],[0,0,0,1,1,1,2,2,2,3,3,3]]
assert sorted(A)==list(range(12))
for a in range(3):
    for b in range(a+1):
        assert Counter((L[a][i],R[b][A[i]]) for i in range(12))==Counter((L[a][i],R[b][i]) for i in range(12)); print('L%d R%d ok'%(a,b))
# free labels in different places can be taken different (place,number): every window then has six different letters.
# pairs of cuts that agree in two different places (two blocks of a TD meet at most once unless in one group)
P=[L[0],L[1],L[2]]+R
for i in range(12):
    for j in range(i):
        s=[k for k in range(6) if P[k][i]==P[k][j]]
        if len(s)>1: print('cuts',j,i,'forced to agree in places',s)
print('A order:',end=' ')
for s in range(12): assert A[A[s]]==s or True
print([ (i,A[i]) for i in range(12) if i<A[i]],'involution',all(A[A[i]]==i for i in range(12)))
