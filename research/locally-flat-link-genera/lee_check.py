"""Independent verification of the smooth gaps. No elimination or search."""
from movies import replay
from check import *

def certificate(d,ref,cert,g):
    signs,_=pd(d,ref)
    direction,terms=cert
    assert direction in (1,-1)
    crossings=parse(d['pd_notation_vector'])
    n=len(signs);r=int(d['components'])
    mask=sum(1<<i for i,a in enumerate(signs) if a*direction<0)
    writhe=direction*sum(signs)
    threshold=2*g+r
    def circles(b):
        # In the given PD, A-smoothing pairs slots 0,1 and 2,3.
        # Put adjacent labels in the same equivalence class.
        assert 0<=b<2**n
        classes=list(range(2*n+1))
        for i,(a,x,c,y) in enumerate(crossings):
            if (b>>i&1)==int(direction>0):x,y=y,x
            for u,v in [(a,x),(c,y)]:
                h,k=classes[u],classes[v]
                classes=[h if t==k else t for t in classes]
        return sorted({frozenset(i for i,a in enumerate(classes) if a==k)
                       for k in classes[1:]},key=min)
    m=len(circles(mask))
    if not terms:
        assert writhe-m>=threshold-2
        return 'direct'
    assert writhe-m==threshold-4
    # Orientations can change which crossing is negatively oriented.
    nxt={}
    for (a,x,c,y),s in zip(crossings,signs):
        nxt[a]=c
        if s>0:nxt[y]=x
        else:nxt[x]=y
    part={x:i for i,comp in enumerate(cycles(nxt)) for x in comp}
    options=set()
    for flip in range(2**r):
        other=mask
        for i,(a,x,_,_) in enumerate(crossings):
            if (flip>>part[a]^flip>>part[x])&1:other ^= 1<<i
        options.add(other)
    error=collections.Counter({mask:1})
    other_used=False
    for index,num,den in terms:
        assert type(index)==int and type(num)==int and den==1 and num in (-1,1)
        if index<0:
            b=-index-1
            assert b!=mask and b in options and b.bit_count()==mask.bit_count()
            assert len(circles(b))==m
            error[b]+=num
            other_used=True
            continue
        unit,b=divmod(index,1<<n)
        source=circles(b)
        assert b.bit_count()+1==mask.bit_count()
        assert unit<=len(source) and len(source)==m-1+2*(unit!=0)
        for i in range(n):
            if b>>i&1:continue
            target=b+2**i
            dst=circles(target)
            assert abs(len(dst)-len(source))==1 and len(dst)<=m
            sign=(-1)**sum(b>>j&1 for j in range(i))
            if len(dst)==m:
                if len(source)<m:
                    assert not unit
                    error[target]+=num*sign
                elif source[unit-1] not in dst:
                    error[target]+=num*sign
    assert not any(error.values()),error
    return 'mixed' if other_used else 'single'

def verify_gap(d,ref,C,L,P):
    n=d['name'];t=C[n]['top']
    assert t is not None and t==C[n]['cyclic']
    g=t+1
    assert str(g)==d['smooth_four_genus'] or n in {'L11n274{1,0}','L11n274{0,1}'}
    tag=certificate(d,ref,L[n],g)
    replay(d,dict(movie=P[n],top=g))
    return tag,t,int(d['components'])

if __name__=='__main__':
    C=json.load(open('certificates.json'));R=release()[0]
    L=json.load(open('lee.json'));P=json.load(open('movies.json'))
    D={d['name']:d for d in workbook()}
    assert P.keys()==C.keys()
    assert L.keys()=={n for n,d in D.items() if d['smooth_four_genus'].isdigit() and
        int(d['smooth_four_genus'])>C[n]['top']}|{'L11n274{1,0}','L11n274{0,1}'}
    tests=[verify_gap(D[n],R[n],C,L,P) for n in L]
    print(len(tests),collections.Counter(a for a,b,c in tests),collections.Counter(b for a,b,c in tests))
