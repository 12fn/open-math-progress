"""Matrices by the perimeter-walk recurrence."""
from itertools import product
def mul(x,y):
 t=list(zip(*y))
 return [[sum(a*b for a,b in zip(row,col)) for col in t] for row in x]
def eye(n):return [[int(i==j) for i in range(n)] for j in range(n)]
def power(a,h):
 b=eye(len(a))
 for _ in range(h): b=mul(b,a)
 return b
H=[[0,1,1],[0,0,1],[1,0,0]]
idx=[p for p in product(range(3),repeat=2) if p!=(1,1)]
P=[eye(8)[idx.index((j,i))] for i,j in idx]
K=eye(8);K[-1][0]+=1
def matrix(l):
 U,V=power(H,l),power(H,4-l)
 return mul([[U[i][k]*V[j][m] for k,m in idx] for i,j in idx],K)
A,B,C=map(matrix,[2,1,3])

if __name__ == "__main__":
    for m in (A,B,C,P):
        for row in m:
            print(*row)
