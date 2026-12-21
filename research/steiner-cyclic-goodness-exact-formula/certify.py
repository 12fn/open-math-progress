"""Proof by coefficient comparisons, affine endpoint cancellation and key counts.
No external packages or solver calls. See proof.md for the reduction.
"""
from collections import Counter
import sys
import formulas as f
sys.path.insert(0,'base')
from base.certify import A, Identity, lin, check_endpoints, check_middle

if not __debug__:
    raise RuntimeError('Run without -O')

def mod(x):
    x=lin(x)
    assert x.a%3==0
    return x.b%3

def check_near():
    assert f.near(1)==[(1,3)]
    for b in range(4):
        a=A(1,int(b<2));s=4*a+b
        runs,extra=f.near_scheme(a,b)
        pos,dif=Identity(),Identity(2)
        for x,y,L in runs:
            assert L>=0
            pos.run(x,L)
            pos.run(y-L+1,L)
            dif.run(y-x-2*L+2,L)
        for x,y in extra:
            pos.point(x);pos.point(y)
            dif.point(y-x)
        pos.run(1,2*s-1,-1)
        pos.point(2*s+int(b<2),-1)
        dif.run(1,2*a+(b+1)//2,-1)
        dif.run(2,2*a+b//2,-1)
        dif.point(s)
        dif.point(s+1,-1)
        pos.check();dif.check()

def family(r,t0,step):
    h=t0%2;c=t0%6
    t=A(step,t0);n=A(step//2,t0//2)
    assert t==2*n+h and t>=2
    v=18*t+r; H=9*t+r//2
    k=5*t+(5*r+19)//18
    s=t-int(r in (1,13)); N=H-2*s
    assert 1<=s and H>3*s and k<=N+1
    X,Y,M,J,L=f.middle(r,t,n,h,c,not step)
    assert M in 'ABC'
    Z=X+Y+t
    balance=Identity()
    balance.run(s+1,N-s,-1)
    if r==1:
        balance.point(s,-1)
        balance.point(s+1)
    if (r,t0,step)==(13,2,0):
        assert J==list(range(5))
        J=[]
    else:
        assert Z>=k
        for d in [X,Y,Z]:balance.run(d,2*t+1)
    D=[]
    prev=-1
    for j in J:
        assert prev<j<=2*t
        prev=j
        l=j+t+int(M=='C')
        if not l<=2*t:l=l-2*t-1
        assert 0<=l<=2*t
        m=3*t-j-l
        x=X+(m if M=='C' else j);y=Y+(m if M=='A' else l)
        for d in (x,y,x+y):
            balance.point(d,-1)
            D.append(d)
    for x,y in L:
        assert 1<=x and 1<=y and k<=x+y<=H
        for d in (x,y,x+y):balance.point(d)
    if r in (9,15):
        assert not L and mod(v)==0
        D+=[N] if r==9 else [t+1,3*t+3,5*t+5,N]
        D.sort(key=lambda d:d.b)
        prev=s
        for d in D:
            assert prev<d<=N
            prev=d
            balance.point(d)
        keys=Counter()
        for x,y,z,i in f.decode(r,c if step else -t0,D):
            assert x+y==z or x+y+z==v
            assert 0<=i<3 and z>=k
            keys[x,i]+=1
            keys[y,(i+mod(x))%3]+=1
            keys[z,i if x+y==z else (i+mod(x+y))%3]+=1
        assert keys==Counter((d,i) for d in D for i in range(3))
    balance.check()
    return D

if __name__=='__main__':
    check_endpoints()
    for r,offset in ((3,1),(7,3),(13,4)):
        for h in range(int(r==13),2):check_middle(r,h,offset)
    check_near()
    assert sorted(f.families)==sorted([(1,2,2),(1,3,2),(13,2,0),(13,4,2),
      (9,2,0),(9,4,0)]+[(9,i,6) for i in (6,7,8,3,10,5)]+[(15,i,6) for i in range(2,8)])
    for args in f.families:family(*args)
    print('All affine and exceptional certificates verified.')
