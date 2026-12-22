"""Test by generating actual copies in cyclic order. No solver."""
from itertools import combinations

def edge(i,j):
    return tuple(sorted((i,j)))

def linked(row):
    word=[]
    for i,m in enumerate(row):
        word.append(i)
        if i: word.append(i-1)
        for j in range(m):word.extend([(i,j)]*2)
    word.append(len(row)-1)
    seen={}
    for i,x in enumerate(word):seen.setdefault(x,[]).append(i)
    return list(map(tuple,seen.values()))

def check(F,n,H,required=None):
    # Match the rotated pattern in increasing host order, checking each
    # edge when its second endpoint is selected. Allow one missing edge.
    N=2*len(F)
    missing=set(combinations(range(n),2))-H
    if required is None:required=missing
    assert required<=missing
    found=set()
    for shift in range(N):
        back={j:i for i,j in (edge((a+shift)%N,(b+shift)%N) for a,b in F)}
        def visit(s,absent):
            i=len(s)
            if i==N:
                assert absent is not None, (shift,s)
                found.add(absent)
                return
            for v in range(s[-1]+1 if s else 0,n-N+i+1):
                bad=absent
                if i in back:
                    e=(s[back[i]],v)
                    if e not in H:
                        if bad or e not in required:continue
                        bad=e
                visit(s+[v],bad)
        visit([],None)
    assert required==found,(len(F),n,required-found)
    print('pattern vertices',N,'host',n,'edges',len(H),'checked additions',len(found))

def band(a,extra):
    L=2*a+3
    C=3*L-5
    H={(i,j) for i,j in combinations(range(C),2)
       if min(j-i,C+i-j) not in range(2,L-2)}
    check(linked([a,a,0]),C+extra,H)

def overlap(row):
    F=linked(row)
    p=len(F)*2
    l=[(i,j) for i,j in F if j-i>1]
    def delete(e):
        v=[i for i in range(p) if i not in e]
        return [(v.index(i),v.index(j)) for i,j in F if (i,j)!=e]
    x=p-4
    T=p-3
    H=set(delete(l[-1]))|{(i+x,j+x) for i,j in delete(l[0])}
    H.update([(1,T-2),(T-3-2*row[-3],x+3),(x+2,x+l[3][1]-2)])
    def pad(i):return i+2*(i>x)
    H={(pad(i),pad(j)) for i,j in H}
    n=2*p-4
    check(F,n,H,{edge(i,j) for i in [x+1,x+2] for j in range(n) if i!=j})

if __name__=='__main__':
    F=linked([1,1,0])
    assert F==[(0,4),(1,2),(3,8),(5,6),(7,9)]
    missing={tuple(map(int,x.split(','))) for x in
        '0,2 0,5 0,7 0,8 0,9 1,4 1,7 1,9 1,10 2,4 2,5 2,8 2,10 3,5 4,7 4,8 4,9 5,7 5,8 6,8 6,9 7,9 7,10 8,10'.split()}
    W=set(combinations(range(11),2))-missing
    for n in (11,12,13):check(F,n,W)
    for a in (1,2,3):
        for extra in (0,1,2):band(a,extra)
    for last in [0,1,2]:
        overlap([0,0,1,0,0,last,0,0])
    overlap([0,0,1,2,0,1,0,0])
    overlap([0,0,1,0,0])
    overlap([0,0,1,0,0,0])
    overlap([0,0,1,2,0,0])
    overlap([0,0,1,0,1,0,0])
    overlap([0,0,1,1,2,0,0])
