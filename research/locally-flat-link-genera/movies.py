"""Independent certificate replay. Requires Regina 7.3.1.1."""
import regina
from check import *
def attach(L,u,s,path,v,k):
    # Signed one-based crossing visits. Positive is upper.
    def number(i):
        assert type(i)==int and 0<=i<2*L.size()
        return (i//2+1)*(1 if i%2 else -1)
    def visit(q):return (q.crossing().index()+1)*(1 if q.strand() else -1)
    A=[c.sign() for c in L.crossings()]
    suc={visit(c.strand(j)):visit(c.strand(j).next()) for c in L.crossings() for j in [0,1]}
    prev={b:a for a,b in suc.items()}
    assert len(suc)==2*len(A) and s in [-1,1] and type(k)==int
    assert len({u,v,*[i for i,_,_ in path]})==2+len(path)
    # Walk an oriented face with region on left, turning clockwise.
    def around(e,h):
        if h==1:
            q=suc[e]
            if q<0:
                return (prev[-q],-1) if A[-q-1]>0 else (-q,1)
            return (-q,1) if A[q-1]>0 else (prev[-q],-1)
        q=e
        if q<0:
            return (-q,1) if A[-q-1]>0 else (prev[-q],-1)
        return (prev[-q],-1) if A[q-1]>0 else (-q,1)
    here=(number(u),s)
    assert len(path)<=1
    visited=set()
    for i,h,_ in path+[[v,s*(-1)**abs(k),0]]:
        assert h in (-1,1)
        assert here not in visited
        visited.add(here)
        a=around(*here)
        while a!=here:
            assert a not in visited
            visited.add(a)
            a=around(*a)
        a=around(*here)
        for step in range(4*len(A)):
            if a==(number(i),h):break
            assert a!=here
            a=around(*a)
        else:raise ValueError('face')
        here=(number(i),-h)
    outgoing=[];returning=[]
    for i,h,o in path:
        assert o in (-1,1)
        e=number(i)
        l=(len(A)+1)*o;r=(len(A)+2)*o
        A.extend([h*o,-h*o])
        outgoing.append(l);returning.insert(0,r)
        first,last=(-r,-l) if h==s else (-l,-r)
        suc[last]=suc[e];suc[first]=last;suc[e]=first
    side=s
    for _ in range(abs(k)):
        A.append(sgn(k))
        q=-side*sgn(k)*len(A)
        outgoing.append(q);returning.insert(0,-q)
        side*=-1
    a,b=number(u),number(v)
    x,y=suc[a],suc[b]
    for source,mid,end in [(a,outgoing,y),(b,returning,x)]:
        suc.update(zip([source]+mid,mid+[end]))
    # no isolated circles when a band is applied
    assert all(bool(c) for c in L.components())
    return regina.Link.fromData(A,cycles(suc))

def replay(d,c):
    code=parse(d['pd_notation_vector'])
    L=regina.Link.fromPD(code)
    assert sorted(L.pdData())==sorted(code)
    r=L.countComponents()
    assert r==int(d['components'])
    knots=changes=saddles=0
    for typ,*args in c['movie']:
        old=L.countComponents()
        if typ==6:
            L=attach(L,*args)
        else:
            assert all(type(i)==int for i in args)
            i=args[0];assert 0<=i<L.size()
            x=L.crossing(i)
            if typ==0:L.resolve(x)
            elif typ==1:assert L.r1(x)
            elif typ==2:assert L.r2(x)
            elif typ==3:
                assert args[1] in (0,1) and L.r3(x,args[1])
            elif typ==4:
                L.change(x);changes+=1
            elif typ==5:
                i,a,b,j,h,l=args
                assert 0<=j<L.size() and {a,b,h,l}<={0,1}
                assert L.r2(x.strand(a),b,L.crossing(j).strand(h),l,True,True)
            else:raise ValueError(typ)
        new=L.countComponents()
        if typ in (0,6):
            assert abs(old-new)==1
            saddles+=1
        else:assert old==new
        knots+=new==1
    assert knots and L.size()==0
    assert 2*c['top']==2-r+saddles-L.countComponents()+2*changes
def goal(d):
    old=d['smooth_four_genus']
    return int(old) if old.isdigit() else 1
if __name__=='__main__':
    movies=json.load(open('movies.json'))
    seen=set()
    for d in workbook():
        n=d['name'];seen.add(n)
        try:replay(d,dict(movie=movies[n],top=goal(d)))
        except:print(n);raise
    assert movies.keys()==seen
    print('movies',len(seen))
