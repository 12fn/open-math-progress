"""Exact checks for Theorem 13 (second cycle family) and for the two examples added after refereeing: (1,7,20,25,12) and (1,2,1,2).
Workers are moved event by event from the model rules (check_model.py). Everything is exact."""
import sys, random
if not __debug__: sys.exit('run without -O')
from fractions import Fraction as F
from math import comb
from check_model import nxt, one_item, schur, fixed
def state(v,j,T=None):
    """(0,..,0, r_1 T,..,r_j T) with n-j zeros; T defaults to the value on the cycle."""
    n=len(v); r=[F(a)/v[-1] for a in v]
    if T is None: T=1/(1+r[j-1])
    return (F(0),)*(n-j)+tuple(r[i]*T for i in range(j))
def conditions(v,j,strict=False):
    n=len(v); W=v[j-1]+v[-1]
    g=[v[i-1]-W for i in range(j+1,n-j+1)]+[v[n-j+m-1]+v[m-1]-W for m in range(1,j)]
    return all(v[i]<=v[i+1] for i in range(j-1)) and all(x>0 if strict else x>=0 for x in g), g
def check_cycle(v,j):
    n=len(v); ok,g=conditions(v,j); assert ok; W=v[j-1]+v[-1]
    st=state(v,j); z=st; tot=F(0); zero=0
    for k in range(n-j):
        assert k==0 or z!=st
        t,z=nxt(v,z); tot+=t; zero+=t==0
    assert z==st and zero==n-j-1 and F(n-j)/tot==(n-j)*W
    assert sum(v)-(n-j)*W==sum(g)>=0                      # output below V unless every condition is an equality
    return F((n-j)*W)/sum(v)
def check_attraction(v,j):
    """start near the cycle: in the form state(v,j,T) after 2(n-j) items, then T-T* is multiplied by -v_j/v_n per period."""
    n=len(v); st=state(v,j); T0=1/(1+F(v[j-1])/v[-1]); eps=F(1,10**4)
    x=(F(0),)+tuple(sorted(min(F(1),max(F(0),c+eps*F(random.randint(-9,9),9))) for c in st[1:]))
    for k in range(n-j): x=nxt(v,x)[1]
    assert x[:n-j]==(0,)*(n-j); early=x!=state(v,j,x[-1]*v[-1]/v[j-1])
    for k in range(n-j): x=nxt(v,x)[1]
    T=x[-1]*v[-1]/v[j-1]; assert x==state(v,j,T)
    for k in range(n-j): x=nxt(v,x)[1]
    T1=x[-1]*v[-1]/v[j-1]; assert x==state(v,j,T1) and T1-T0==-F(v[j-1])/v[-1]*(T-T0); return early
def random_line(n,j,tie):
    a=sorted(random.randint(1,12) for _ in range(j)); last=random.randint(1,25); W=a[-1]+last; e=lambda:0 if tie and random.random()<.6 else random.randint(1,9)
    return a+[W+e() for _ in range(n-2*j)]+[max(1,W-a[m]+e()) for m in range(j-1)]+[last]
if __name__=='__main__':
    random.seed(13); c=at=late=eq=refused=0
    for n in range(2,11):
        for j in range(1,n//2+1):
            for q in range(40):
                v=random_line(n,j,q%2); r=check_cycle(v,j); c+=1; eq+=r==1
                if v[j-1]<v[-1] and conditions(v,j,True)[0] and n-j>1: late+=check_attraction(v,j); at+=1
                if j>1: u=list(v); u[n-j]=v[j-1]+v[-1]-v[0]-1; assert not conditions(u,j)[0]; refused+=1       # (iii) broken at m = 1
    assert c==1000 and eq>50 and at>250 and late>30 and refused>500,(c,eq,at,late,refused)
    print('Theorem 13: cycle, period, output and number of time-0 items exact on',c,'random lines, n = 2..10, all j (',eq,'with every condition an equality: output = V)')
    print('attraction:',at,'lines, exact form after two periods (',late,'of them needed the second period), factor -v_j/v_n confirmed')
    v=(1,7,20,25,12); assert schur(v) and conditions(v,2,True)[0] and v[1]<v[0]+v[4]; r=check_cycle(v,2); assert r==F(57,65) and state(v,2)==(0,0,0,F(1,19),F(7,19)); check_attraction(v,2)
    print(v,'passes the root test, cycle of period 3, output/best =',r)
    for n in range(5,11):                                 # part (c): (z+t)^(n-3) (z+d)^2, a stable member with j = 2 for every n >= 5
        d=F(1,100); t=1-F(1,10**5); p=[F(1)]              # coefficients, highest power first
        for root in [t]*(n-3)+[d]*2: p=[a+root*b for a,b in zip(p+[F(0)],[F(0)]+p)]
        v=p[::-1]; assert conditions(v,2,True)[0] and v[1]<v[-1] and v[1]<v[0]+v[-1] and (n>8 or schur(v)); r=check_cycle(v,2); check_attraction(v,2)
        assert F(n-2,2**(n-3))<r<F(n-2,2**(n-3))*(1+F(5,100)); print('n =',n,'j = 2 inside the root region: output/best %.4f, limit (n-2)/2^(n-3) = %.4f'%(r,(n-2)/2**(n-3)))
    v=(1,2,1,2); st=(F(0),F(1,6),F(29,60),F(19,30)); z=st; r=[F(a,2) for a in v]
    for k in range(4):
        assert k==0 or z!=st
        t,y=one_item(v,z); assert all(y[i]==z[i]+r[i]*2*t for i in range(4)); z=(F(0),)+tuple(y[:-1])   # nobody blocked
    assert z==st!=fixed(v) and not schur(v); print('(1,2,1,2): a start that returns after 4 items, nobody blocked, not the balanced state')
    assert max((90,10,99))<100 and not schur((90,10,99,100)) and 99+90>100+10; print('(90,10,99,100): last worker strictly the fastest, fails the root test')
    print('ALL OK')
