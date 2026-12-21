"""Numerical kernel guesses and rational linear elimination for discovery."""
from fractions import Fraction as Q
from search import project, run

def red(A,tol=1.e-8):
    A=[r[:] for r in A]
    i=0
    piv=[]
    for j in range(len(A[0])):
        if i==len(A):break
        k=max(range(i,len(A)),key=lambda k:abs(A[k][j]))
        if abs(A[k][j])<=tol:continue
        piv.append(j)
        A[k],A[i]=A[i],A[k]
        A[i]=[x/A[i][j] for x in A[i]]
        for k,r in enumerate(A):
            if k!=i and r[j]:A[k]=[x-r[j]*y for x,y in zip(r,A[i])]
        i+=1
    return A[:i],piv

def null(A):
    R,piv=red(A)
    return [[-R[piv.index(i)][j] if i in piv else int(i==j) for i in range(len(A[0]))] for j in range(len(A[0])) if j not in piv]

if __name__=='__main__':
    for N,u in [(301,Q(25,9)),(27,3),(300,4),(25,3),(3,Q(25,9)),(23,5),(24,4),(60,2)]:
        C=run(N,u,500)
        for o in (0,8):
            D=[r[o:o+8] for r in C[o:o+8]]
            print([round(x,6) for x in sorted(project([r[:] for r in D]))])
            for r in null(D):
                print(' '.join(str(Q(x).limit_denominator(100)) for x in r))
