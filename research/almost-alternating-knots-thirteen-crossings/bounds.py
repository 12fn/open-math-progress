"""Kauffman bracket state sum, independent of Regina. Verify lower-bound witnesses."""
from math import comb
from collections import Counter
from homology import cells,verify
import json
def bracket(pd):
    n=len(pd)
    writhe=sum(1 if (b-d)%(2*n)==1 else -1 for a,b,c,d in pd)
    terms=Counter()
    links=list(range(2*n+1))
    # Join both pairs at each leaf of the resolution cube; labels start at 1.
    def recurse(v,degree,roots,nc):
        if v==n:
            m=nc-1
            for r in range(m+1):
                e=degree-3*writhe+2*m-4*r
                terms[-e//2]+=(-1 if (m+writhe)%2 else 1)*comb(m,r)
            return
        a,b,c,d=pd[v]
        for u,w,s in ((b,d,1),(d,b,-1)):
            R=roots.copy()
            h=nc
            for x,y in ((a,u),(c,w)):
                while R[x]!=x:x=R[x]
                while R[y]!=y:y=R[y]
                if x!=y:
                    R[x]=y
                    h-=1
            recurse(v+1,degree+s,R,h)
    recurse(0,0,links,2*n)
    a=min(i for i in terms if terms[i]);b=max(i for i in terms if terms[i])
    return [a,[terms[i] for i in range(a,b+1,2)]]

def lower(k,p,kind,J):
    if kind=='width':
        verify(p,cells[int(k[4:])],False)
        return
    if bracket(p)!=J:raise ValueError('Jones state sum')
    a,c=J
    if kind=='Jones':
        if min(abs(c[0]),abs(c[-1]))<=1:raise ValueError('unit')
    elif kind=='extremal':
        pts=cells[int(k[4:])]
        if abs(c[0])<=1 or a+2*(len(c)-1)+1!=pts[0][1]:raise ValueError('Jones ends')
        verify(p,pts,True)
    else:raise ValueError('unknown lower bound')

def audit(D):
    J=json.load(open('jones.json'))
    result={}
    if set(J)!=set(D):raise ValueError('Jones coverage')
    for k,(_,_,p) in D.items():
        a,c=J[k]
        if min(abs(c[0]),abs(c[-1]))>1:result[k]='Jones'
    for i in cells:
        result['13n_'+str(i)]='extremal' if i<=2533 else 'width'
    for k,b in result.items():
        lower(k,D[k][2],b,J[k])
    return result
if __name__=='__main__':
    print(Counter(audit(json.load(open('rows.json'))).values()))
