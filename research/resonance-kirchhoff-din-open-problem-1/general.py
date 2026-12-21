"""Six-state determinant sum of general.md on a prescribed tree of hexagons.
Each input cell is a cyclic list of six distinct, comparable vertex labels.
The input must obey the tree and disjoint-interface hypotheses.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod, lcm
from pathlib import Path
import json

# coefficient triples modulo t^3
def mul(a,b):
    return (a[0]*b[0], a[0]*b[1]+a[1]*b[0],
            a[2]*b[0]+a[1]*b[1]+a[0]*b[2])

def add(a,b,sign=1):
    return tuple(x+sign*y for x,y in zip(a,b))

one,zero = (1,0,0),(0,0,0)
def states(e):
    return [((),())]+[((x,),(y,)) for x in e for y in e]+[(e,e)]

def parity(L):
    return (-1)**sum(y<x for j,x in enumerate(L) for y in L[j+1:])

def index(faces):
    # Cyclic edge labels, and oriented ratios on both sides of every interface.
    edges = [[tuple(sorted((f[i-1],f[i]))) for i in range(6)] for f in faces]
    owner = {}
    adj = [{} for _ in faces]
    for i,row in enumerate(edges):
        for e in row:
            if e in owner:
                j = owner[e]
                adj[j][e],adj[i][e] = i,j
            else:
                owner[e]=i
    stack = [(0,None)]
    for i,parent in stack:
        stack.extend((j,e) for e,j in adj[i].items() if e!=parent)
    ratio = {}
    def classes(i,omit):
        A=[F(1),F(1)]
        for b,e in enumerate(edges[i]):
            if e!=omit and e in adj[i]:
                A[b%2]*=ratio[adj[i][e],e]
        return A
    def send(i,e):
        A=classes(i,e)
        ratio[i,e]=sum(A)/A[edges[i].index(e)%2]
    for i,e in reversed(stack[1:]):
        send(i,e)
    p = {}
    for i,parent in stack:
        for e in adj[i]:
            if e!=parent:
                send(i,e)
        A=classes(i,None)
        for b,e in enumerate(edges[i]):
            if e not in adj[i]:
                p[e]=A[b%2]/sum(A)
            elif e!=parent:
                p[e]=1/(ratio[i,e]+ratio[adj[i][e],e]-1)
    # Use C L + t I to do all polynomial arithmetic with integers.
    C=lcm(*(v.denominator for v in p.values()))
    partial={}
    for i,parent in reversed(stack):
        T=parent or ()
        D=tuple(sorted(set(faces[i])-set(T)))
        W={(u,v):zero for u in faces[i] for v in faces[i]}
        for u in D:
            W[u,u]=(0,1,0)
        for e in edges[i]:
            if e==parent: continue
            x,y=e
            weight=(int(C*p[e]),0,0)
            W[x,x]=add(W[x,x],weight)
            W[y,y]=add(W[y,y],weight)
            W[x,y]=W[y,x]=add(zero,weight,-1)

        @lru_cache(None)
        def minor(U,V):
            if not U: return one
            ans=zero
            for j,v in enumerate(V):
                z=W[U[0],v]
                if z!=zero:
                    ans=add(ans,mul(z,minor(U[1:],V[:j]+V[j+1:])),(-1)**j)
            return ans

        def unused(U,R):
            L=tuple(x for x in U if x not in R)
            return L,parity(tuple(U.index(x) for x in R+L))
        children=[partial[j] for e,j in adj[i].items() if e!=parent]
        terms=[]
        for combo in product(*(z.items() for z in children)):
            rows,cols,coef=(),(),one
            for (I,J),v in combo:
                rows+=I
                cols+=J
                coef=mul(coef,v)
            if coef!=zero: terms.append((rows,cols,coef))
        partial[i]={}
        for I,J in (states(T) if T else [((),())]):
            out=zero
            for R,S,v in terms:
                U,s=unused(D+I,R)
                V,t=unused(D+J,S)
                out=add(out,mul(v,minor(U,V)),s*t)
            partial[i][I,J]=out
        minor.cache_clear()
    a,b,c=partial[0][(),()]
    if a or b<=0: raise ArithmeticError('invalid determinant')
    return F((4*len(faces)+2)*C*c,b)

def cells(centers):
    return [[(x+u,y+v) for u,v in ((1,1),(-1,1),(-2,0),(-1,-1),(1,-1),(2,0))]
            for x,y in centers]

if __name__=='__main__':
    base=Path(__file__).parent/'certificates'
    def test(P,num,den):
        for centers in (P,P[::-1]):
            if index(cells(centers))!=F(num,den):
                raise ValueError((centers,num,den))
    for a,b,c,_,num,den in json.loads((base/'stars.json').read_text()):
        test([(0,0)]+[(0,2*i) for i in range(1,a+1)]+
             [(3*i,-i) for i in range(1,b+1)]+[(-3*i,-i) for i in range(1,c+1)],num,den)
    for label,obj in json.loads((base/'chains.json').read_text()).items():
        tail={'linear':[(0,4),(0,6)],'zigzag':[(-3,3),(-3,5)],'bent':[(-3,3),(-6,2)]}[label]
        test([(0,0),(0,2)]+tail,*obj['value'][1:])
    print('Six-state evaluations agree with certificates in both root orders')
