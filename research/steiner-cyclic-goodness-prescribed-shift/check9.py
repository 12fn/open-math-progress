"""Certify the residue 9 data, with common key and finite checks."""
from collections import Counter
from verify import A,Identity
import nine as f
from boundary import boundary
from endpoints import scheme

def end(t0):
    b=t0%4
    if not b%2:return
    a=A(1,t0//4);t=4*a+b
    assert a>=1
    drop,add=f.endpoint_changes(a,b)
    order=sorted(drop,key=lambda w:w[0].b)
    assert all(w[0]<z[0] for w,z in zip(order,order[1:]))
    runs,E=scheme(a,b)
    pos,dif=Identity(),Identity()
    for x,y,d in drop:
        z=x+d
        assert z==y or z==2*t+1 and y==2*t
        assert (x,z) in E or any(x>=p and x<p+L and z==q-(x-p) for p,q,L in runs),(x,y,d)
        pos.point(x);pos.point(y);dif.point(d)
    for x,y,d in add:
        assert 0<=x<y<=2*t and 1<=d<=t
        assert x+d==y or d+x+y==4*t+1
        pos.point(x,-1);pos.point(y,-1);dif.point(d,-1)
    pos.point(1,-1);pos.point(0)
    pos.check();dif.check()

def mid(R,t0):
    """Account for all distances between the ordinary endpoint sets."""
    n=A(1,t0//2);h=t0%2;t=2*n+h
    N=7*t+4;k=5*t+3
    u,X,Y,M,J,L,D=f.conf(R,n,h)
    assert u>=1 and M in range(6)
    T=Identity()
    T.run(t+1,N-t,-1)
    if h:
        T.point(N);T.point(N+1,-1)
    Z=X+Y+u
    assert Z>=k or (Z==k-1 and M==3 and u-1 in J)
    for d in X,Y,Z:T.run(d,2*u+1)
    prev=-1
    for j in J:
        assert prev<j<=2*u
        prev=j
        l=j+u+M%2
        if not l<=2*u:l=l-2*u-1
        assert 0<=l<=2*u
        m=3*u-j-l
        x=X+(m if M//2==2 else j);y=Y+(m if M//2==1 else l)
        for d in x,y,x+y:T.point(d,-1)
    for x,y,z in L:
        assert x+y==z and z>=k
        for d in x,y,z:T.point(d)
    for d in D:T.point(d)
    T.check()
    v=18*t+9
    raw=R['base'][0]
    assert D[raw.index(3603)]==6*t+3
    equations(R,D,k,v)
    for d,e in zip(D,raw):
        i=(e+150)//300
        assert 4*d==i*(2*t+1)+(1+2*h)*(4*e-1201*i)

def equations(R,D,k,v):
    # Prove the very same fold branch used in the normalized keys.
    raw=R['base'][0]
    for s,rows in R['tiles']:
        for i,j,l,c in rows:
            x,y,z=D[i],D[j],D[l]
            assert z>=k
            if raw[i]+raw[j]==raw[l]:assert x+y==z
            else:assert x+y+z==v

def check_tiles(R,offset,qindex):
    D,m=R['base']
    N=len(D)
    assert len(m)==N and len(offset)==N and offset[qindex]==0
    # Work over the integers for the boundary, modulo each length for holes.
    join=len(R["tiles"])>1
    for s,rows in R['tiles']:
        keys=set();actual=Counter()
        for i,j,l,c in rows:
            assert 0<=i<N and 0<=j<N and 0<=l<N and 0<=c<s
            dy=offset[i]+m[i]-m[j]
            dz=(0 if D[i]+D[j]==D[l] else -offset[l])+m[i]-m[l]
            for a,b in [(i,c),(j,c+dy),(l,c+dz)]:
                assert (a,b%s) not in keys
                keys.add((a,b%s))
                actual[a,b]+=1
        holes={(a,b) for a in range(N) for b in range(s)}-keys
        assert len(holes)==s%3 and all(a==qindex for a,b in holes)
        if join:
            assert holes==({(qindex,0)} if s%3 else set())
            actual.update(holes)
            P,Q=boundary(N)
            actual.update(P)
            actual.update((a,s+b) for a,b in Q)
            expected=Counter((a,b) for a in range(N) for b in range(s))
            expected.update(Q)
            expected.update((a,s+b) for a,b in P)
            assert actual==expected

def colors(R):
    D,m=R['base']
    assert len(D)==19 and D==f.conf(R,300,0)[-1]
    check_tiles(R,[4*d-1201*((d+150)//300) for d in D],D.index(3603))

def finite(v,s,L,W):
    """Check a direct certificate, then reconstruct the actual STS."""
    k=(5*v+19)//18-int(v%18==15 and s==5);H=v//2
    seen=set()
    for x,y in L:
        z=min(x+y,v-x-y)
        assert z>=k
        for d in (x,y,z):
            assert 1<=d<=H
            for c in range(s):
                assert (d,c) not in seen
                seen.add((d,c))
    for x,y,z,c in W:
        assert 0<=c<s and z==min(x+y,v-x-y) and z>=k
        for d,i in [(x,c),(y,c+x),(z,c if x+y==z else c-z)]:
            assert 1<=d<=H and (d,i%s) not in seen
            seen.add((d,i%s))
    assert all((d,i) in seen for d in range(1,H+1) if d!=v//3 for i in range(s))
    assert H*s-len(seen)==s%3
    blocks=set();pairs=set()
    for step,m,B in f.raw(v,s,L,W):
        for j in range(m):
            x,y,z=T=tuple(sorted((a+j*step)%v for a in B))
            assert max(y-x,z-y,v+x-z)<=v-k
            blocks.add(T)
            for P in (x,y),(x,z),(y,z):
                assert P[0]<P[1] and P not in pairs
                pairs.add(P)
    assert len(pairs)==v*(v-1)//2
    assert all(tuple(sorted((x+s)%v for x in B)) in blocks for B in blocks)

def check9():
    end(13);end(11)
    for s in [5,7,11]:
        R=f.data(f.tag(s))
        assert [x for x,_ in R['tiles']]==([3,7] if s==7 else [s])
        colors(R)
        mid(R,6);mid(R,13 if s==7 else 15)
    for t in range(2,15):
        v=18*t+9
        for s in range(2,v+1):
            if v%s==0 and s%3:
                finite(v,s,*f.parts(t,s))
    print('Verified residue 9.')
if __name__=='__main__':check9()
