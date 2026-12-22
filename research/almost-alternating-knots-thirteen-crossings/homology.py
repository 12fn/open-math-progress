"""Exact rational Khovanov ranks for selected cells. No knot software."""
from itertools import combinations
from math import gcd
import json

# (homological, quantum) in the standard unreduced normalization
cells={
 588:((8,23),(4,11)),1907:((8,23),(4,11)),
 2492:((7,21),(4,11)),2533:((4,11),(0,-1)),
 3663:((-5,-7),(6,9)),4587:((0,11),(11,27)),
 4639:((0,9),(11,25)),5016:((0,11),(11,27))}
def circles(pd,mask):
    # circles encoded by bit sets of arc labels
    sets=[1<<i for i in range(2*len(pd)+1)]
    for v,r in enumerate(pd):
        b=(mask>>v)&1
        for a,c in [(r[b],r[b+1]),(r[b+2],r[(b+3)%4])]:
            x=sets[a]|sets[c]
            y=x
            while y:
                sets[(y&-y).bit_length()-1]=x
                y&=y-1
    return set(sets[1:])

def matrix(source,target,states,n):
    # Enhanced state represented by mask and union of its X-labelled circles
    for m,x in source:
        col={}
        for v in range(n):
            t=m|(1<<v)
            if t==m:continue
            before=states[m]-states[t]
            after=states[t]-states[m]
            u=sum(before)
            if len(before)==2:
                if x&u==u:continue # XX=0
                ys=[x|u if x&u else x]
            else:
                ys=[x] if x&u else [x|a for a in after]
            for y in ys:
                col[target[t,y]]=(-1)**((m&(1<<v)-1).bit_count())
        yield col

def rank(cols):
    # sparse integer elimination over Q
    basis={}
    for c in cols:
        while c:
            j=max(c)
            if j not in basis:
                basis[j]=c
                break
            b=basis[j]
            a,h=c[j],b[j]
            if h!=1:c={k:t*h for k,t in c.items()}
            for k,t in b.items():
                val=c.get(k,0)-a*t
                if val:c[k]=val
                elif k in c:del c[k]
            if abs(h)>1 and c:
                g=gcd(*c.values())
                if g>1:c={k:t//g for k,t in c.items()}
    return len(basis)

def dimension(pd,i,j):
    n=len(pd)
    minus=sum((d-b)%(2*n)==1 for a,b,c,d in pd)
    groups=[{}, {}, {}]
    states={}
    for m in range(1<<n):
        r=m.bit_count()
        slot=r-minus-i+1
        if not 0<=slot<=2:continue
        C=states[m]=circles(pd,m)
        twice=len(C)+r+n-3*minus-j
        if twice<0 or twice%2:continue
        G=groups[slot]
        for S in combinations(C,twice//2):G[m,sum(S)]=len(G)
    a,b,c=groups
    return len(b)-rank(matrix(a,b,states,n))-rank(matrix(b,c,states,n))
def verify(pd,points,extremal):
    (p,q),(s,t)=points
    if 2*s-t-(2*p-q)<(4 if extremal else 6):raise ValueError('diagonals')
    for i,j in points:
        if dimension(pd,i,j)<=0:raise ValueError('absent cell')
if __name__=='__main__':
 D=json.load(open('rows.json'))
 for k,x in cells.items():
    p=D['13n_'+str(k)][2]
    print(k,[dimension(p,*a) for a in x],flush=True)
