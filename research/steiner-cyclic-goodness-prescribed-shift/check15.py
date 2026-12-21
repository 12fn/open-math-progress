"""Certify both modes of the residue 15 construction."""
from check9 import check_tiles,finite,equations
from verify import A,Identity
import fifteen as f

def ep(m,b,a0):
    a=A(1,a0);t=4*a+b
    runs,extra=f.ep(m,a,b)
    pos,dif=Identity(),Identity(2)
    for x,y,l in runs:
        assert l>=0 and y-x-2*l+2>=1
        pos.run(x,l);pos.run(y-l+1,l)
        dif.run(y-x-2*l+2,l)
    for x,y,d in extra:
        assert x<y and (y==x+d or x+y+d==4*t+1)
        pos.point(x);pos.point(y);dif.point(d)
    for x in [1+m,t+2+m]:pos.run(x,t-2,-1)
    dif.run(2,2*a+(b-1)//2,-1)
    dif.run(3,2*a+b//2-1,-1)
    pos.check();dif.check()

def general(s,h,n0):
    """s=19 selects the joined file for all remaining shifts."""
    m=int(s==11);R=f.params(s)
    n=A(1,n0);t=2*n+h;k=5*t+5;N=7*t+7;v=18*t+15
    D=f.pool(R,t)
    T=Identity()
    T.run(t+1,N-t,-1)
    extra=[1,t,N+1,N+t,N+t+1,N+t+2] if m else [1,t,N+t-1,N+t,N+t+1,N+2*t]
    for d in extra:T.point(d,-1)
    u,X,Y,M,J,L=f.mid(m,n,h)
    Z=X+Y+u
    assert u>=1 and M in range(6)
    assert Z>=k or (Z==k-1 and ((M==2 and u in J) or (M==3 and u-1 in J) or (M==5 and 2*u in J)))
    for x in [X,Y,Z]:T.run(x,2*u+1)
    prev=-1
    for j in J:
        assert prev<j<=2*u
        prev=j
        l=j+u+(M%2)
        if not l<=2*u:l=l-2*u-1
        assert 0<=l<=2*u
        r=3*u-l-j
        x=X+(r if M//2==2 else j);y=Y+(r if M//2==1 else l)
        for d in x,y,x+y:T.point(d,-1)
    for x,y,z in L:
        assert x+y==z and z>=k
        for d in x,y,z:T.point(d)
    for d in D:T.point(d)
    T.check()
    equations(R,D,k-int(s==5),v)
    assert len(D)==(19 if m else 13)
    assert [p for p,_ in R['tiles']]==([s] if s in (5,7,11,17) else [3,10])
    raw=R['base'][0]
    offset=[6*d-3605*((d+300)//600) for d in raw]
    for x,o,d in zip(D,offset,raw):assert 6*x==o+((d+300)//600)*(6*t+5)
    assert D[raw.index(3605)]==6*t+5
    check_tiles(R,offset,raw.index(3605))

def check15():
    for mode in (0,1):
        for b in range(4):
            ep(mode,b,2 if mode or b==0 else 3)
    for s in (5,7,11,17,19):
        for h in (0,1):
            general(s,h,6 if s==11 else 4)
    for t in range(2,16):
        v=18*t+15
        for s in range(2,v+1):
            if v%s==0 and s%3:
                finite(v,s,*f.parts(t,s))
    print('Verified residue 15.')

if __name__=='__main__':check15()
