"""Cross-check the finite early and short phase claims.
Use the inverse end points and integer equations, comparing against the
submitted results only after deriving the test values.
"""
from fixed import early,origin
from cases import *
from functools import lru_cache
import subprocess,sys
sys.path.insert(0,str(root))
import checksmall

def initial(e,C,r,events):
    a=2**(e-2)
    for k,l,u,v,w in events:
        T=2**k;H=2**l
        # For any first reversal the prefix is on one of the two rays
        # chosen by this congruence. Cancel q after clearing v.
        for c,rb in ((C,r),(5*a-C,-r)):
            if (v*T*rb-4*a*w)%(a*(v&-v)):continue
            for m in range(T):
                # Enlarge [-T/(2J),T+T/(2J)] to the stated outer interval.
                # Multiplying (3) by 25*a*a*v suffices for both endpoints.
                offset=(m*v+u)*25*a*a
                slope=(T*c*v-5*a*(m*v+w))*T*H
                left=offset+min(25*slope,28*slope)
                right=offset+max(25*slope,28*slope)
                den=25*a*a*v
                slack=2**20  # same enlarged tolerance as in §§6 and 12
                if (left-T*den)*slack<=den and right*slack>=-den:
                    raise AssertionError((e,C,r,k,l,u,v,w,m))

def geometry(e):
    a=2**(e-2)
    events=set()
    for (s,loss),rows in early.items():
        k=e-loss
        if k<0 or k>=e-2 or s<loss or s>e+3:continue
        for i,o,u,v,w in rows:
            for l in range(s,e+4):
                T=1<<k;h=T<<(l-s)
                if 5*i*h<=2*a and 28*o*h>=10*a:events.add((k,l,u,v,w))
    return events

@lru_cache(None)
def critical(e,C,r):
    a=2**(e-2)
    result=set()
    for k in range(e-2,2*e):
        T=2**k;t=T//a
        # Enumerate d first and deduce m2. Both senses of the
        # interval are kept for a possible reversal.
        for d in range(-3*a,3*a+1):
            if not d or (2*C*t-d)%5:continue
            M2=(2*C*t-d)//5
            for l in range((3*a//abs(d)).bit_length()):
                H=1<<l
                J=(1<<(e+40))//(H*T)
                P=gcd(t*r-2*M2,T)
                if P*2*H>=J:P=T
                for offset in ((1,) if M2%2 else (0,2)):
                    m=(M2-offset)//2
                    if not 0<=m<T: continue
                    L=m-m%P
                    for rho in ([0] if offset==1 else [offset-1,0] if l else [offset-1]):
                        # 10W=2th+J*(5*M2+10*rho+5*d*t*H)+4*d*delta.
                        # Extreme near edge of the open band. Use the
                        # upper support for positive, lower for negative.
                        end=L+(P if d>0 else 0)
                        bias= -P*end + ((P-1)*T if d>0 else 0)
                        A=5*M2+10*rho+5*d*t*H-10*end
                        if A:
                            assert A*d>0 and (J*A-10*bias)*(1 if d>0 else -1)>5*a*t
                        else:
                            assert not l and t<=2
                            result.add((d,t,bias))
    return result

def run(e):
    a=2**(e-2)
    name=('eleven' if e==11 else 'twelve')+'.txt'
    data=table(name)
    pairs=set();group=set();cases=[]
    for q,mu,*row in data:
        assert (q,mu) not in group and row and len(row)%2==0
        group.add((q,mu))
        for c,h in zip(row[::2],row[1::2]):
            b,rem=divmod(4*c*q+h,5)
            assert rem==0 and b%2==1 and 2*abs(h)<5*a
            assert c%5 in [2,3] and c%2
            if e==12:
                assert 77<=c<=947 and all(abs((c*2**i+2560)%5120-2560)>=48 for i in range(5))
            else:assert 23<=c<=197
            r=b*pow(q,-1,a)%a
            pairs.add((c,r)); cases.append((q,c,h,r))
    assert group=={(q,mu) for q in range(5*a) if q%2 and q%5 for mu in range(4)}
    formula=table('special'+('' if e==11 else '12')+'.txt')
    for Q,mu,A,B in formula:
        assert (Q,mu) in group
        assert A in [20,21,22] and 1<=B<=39 or (e,Q,mu,A,B)==(12,4079,2,5446,-17)
        M=e+40+(mu-e)%4
        for i in range(2):
            n=A*2**M//(1024 if A==5446 else 4)+2**e*B
            assert (n>>e)%(5*a)==Q
            M+=4
    assert len({(x,y) for x,y,*r in formula})==len(formula)
    geo=geometry(e)
    for c,r in pairs:initial(e,c,r,geo)
    ratios={(s,u,v) for s in range(1,e-1) for _,u,v in origin[s] if v&-v==v}
    print('e',e,'early',len(pairs),'pairs',len(geo),'equations',len(ratios),'dyadic tuples',flush=True)
    flags=0
    for q,c,h,r in cases:
        zero=critical(e,c,r)
        assert zero==checksmall.short(c,r,e)
        caps=[(1 if d>0 else -1)*(10*b-2*t*h)//(4*abs(d)) for d,t,b in zero]
        assert all(cap<5*a for cap in caps)
        flag=any(q<=cap for cap in caps)
        assert flag==checksmall.check(c,r,h,q,e)
        flags+=flag
    print('e',e,'groups',len(group),'choices',len(cases),'short flags',flags,'exceptions',len(formula),flush=True)
    # Ratios for the long recursion, compare complete sets after generating them.
    binary=Path.cwd()/'submitted-small'
    subprocess.run(['g++','-std=c++20','-O3',f'-DEXPONENT={e}',root/'small.cpp','-o',binary],check=True)
    reported={tuple(map(int,row[1:].split())) for row in subprocess.check_output([binary],text=True,input='').splitlines()}
    assert reported==ratios,(len(reported),len(ratios))
    print('Dyadic sets match',e,flush=True)
if __name__=='__main__':
    run(11);run(12)
