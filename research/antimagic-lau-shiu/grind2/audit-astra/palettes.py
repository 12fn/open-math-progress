"""Exhaustion on colour pairs, no candidate formula or supplied code.

Give 0,1,2 names in order of *frequency as the independent-set colour*.
For each histogram, parallel edges of the resulting colour triangle are a
class of b or bm labels per component. The sums on these three classes
are determined by the three vertex sums. Search every integer possibility
for the latter, using disjoint label bounds as necessary pruning only.
"""
from graph import ROOT
from itertools import permutations
from math import gcd, lcm

def histograms(a):
    for n0 in range(a,(a+2)//3-1,-1):
        for n1 in range(min(a-n0,n0),(a-n0+1)//2-1,-1):
            yield (n0,n1,a-n0-n1)

def candidates(a,b,m,n):
    q=a*b*(2*m+1)
    scale=b*m*lcm(*range(1,a+1))
    w=[m*t+b*(a-t) for t in n]  # number of vertices per colour
    def limits(t,num):
        # All vertices of a fixed colour are independent
        d=2*b*m*t+(m+1)*b*(a-t)
        lo=(d*(d+1)+2*num-1)//(2*num)
        hi=d*(2*q+1-d)//(2*num)
        for r in [2*b]*(t>0)+[m+1]*(t<a):
            lo=max(lo,r*(r+1)//2)
            hi=min(hi,r*(2*q+1-r)//2)
        return lo,hi
    (l,h),(j,k),(u,v)=[limits(t,count) for t,count in zip(n,w)]
    # Solve w[0]*x+w[1]*y+w[2]*z=q*(q+1), including divisibility.
    g=gcd(w[1],w[2])
    step=w[2]//g
    inv=pow(w[1]//g,-1,step)
    for x in range(l,h+1):
        S=q*(q+1)-w[0]*x
        if S%g:continue
        low=max(j,(S-v*w[2]+w[1]-1)//w[1],x+1 if n[0]==n[1] else j)
        high=min(k,(S-u*w[2])//w[1])
        for y in range(low+(S//g*inv-low)%step,high+1,step):
            z=(S-y*w[1])//w[2]
            if x==y or x==z or y==z or (n[1]==n[2] and y>z):continue
            C=x,y,z
            blocks=[]
            for i,count in enumerate(n):
                if not count:continue
                # Vertex sum totals per colour in ONE component
                V=[c*(m if i==r else b) for r,c in enumerate(C)]
                total,odd=divmod(sum(V),2)
                if odd:break
                # Complement of colour class r's star union = opposite edge bundle
                for r in range(3):
                    size=b if r==i else b*m
                    mass=total-V[r]
                    d=count*size
                    if not d*(d+1)<=2*count*mass<=d*(2*q+1-d):break
                    blocks.append((d,count*mass))
                else:continue
                break
            else:
                # Denominators are b or b*m (before merging). No floating point.
                d=mass=0
                for size,s in sorted(blocks,key=lambda it:it[1]*(scale)//it[0]):
                    d+=size
                    mass+=s
                    if 2*mass<d*(d+1):break
                else:
                    assert d==q and 2*mass==q*(q+1)
                    yield C

def best(a,b,m,n):
    # Pick central matching totals, then minimize their spread.
    q=a*b*(2*m+1)
    def score(C):
        M=[(b*sum(C)-(m+b)*C[i])-b*(q+1) for i in range(3) if n[i]]
        return max(map(abs,M)),sum(map(abs,M)),max(C)-min(C)
    return min(candidates(a,b,m,n),key=score,default=None)

def book():
    # Enumerate all 10! orders. Track the minimum for proper assignments.
    best=9
    count=0
    for p,a,b,c,d,r,e,f,g,h in permutations(range(1,11)):
        u=p+a+c;v=p+b+d;w=r+e+g;z=r+f+h
        if u==v or w==z or u in (a+b,c+d) or v in (a+b,c+d) or w in (e+f,g+h) or z in (e+f,g+h):continue
        best=min(best,len({u,v,w,z,a+b,c+d,e+f,g+h}))
        count+=1
    print('book 10! proper',count,'minimum',best)
    assert best==4

def suite():
    for a,b,mm in [(2,3,range(2,15)),(4,3,range(2,13)),(6,3,[2,3,7]),(8,3,[2,3]),
                   (2,5,[2,3,4,5,6,7,9,13,19,20]),(4,5,[4,5]),(2,9,[10]),(4,9,[10])]:
        for m in mm:
            yield a,b,m

if __name__=='__main__':
    book()
    for a,b,m in suite():
        cases=[sum(1 for C in candidates(a,b,m,n)) for n in histograms(a)]
        print((a,b,m),cases,sum(cases))
