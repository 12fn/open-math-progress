"""Standalone checker, Python 3.9+, standard library only. All bounds rational."""
import json, sys
from math import comb, factorial
from fractions import Fraction as Q

D = 10**50
P = 10**15
N = 14

def require(b, why):
    if not b:
        raise ValueError(why)

def pair(x):
    require(type(x)==list and len(x)==2 and all(type(a)==int for a in x)
            and 0<x[0]<=x[1]<D and x[1]-x[0]<=1, 'root interval')
    return tuple(Q(i,D) for i in x)

# A piecewise polynomial is a list of (left endpoint, coefficients in
# increasing degree). The rightmost piece extends to infinity.
def piece(table,x):
    return next(p for t,p in reversed(table) if t<=x)

def evaluate(poly,x):
    v=Q(0)
    for a in reversed(poly): v=v*x+a
    return v

def lift(poly,m):
    # (1-x)^m P(x/(1-x))
    a=[Q(0)]*(m+1)
    for j,c in enumerate(poly):
        for k in range(m-j+1): a[j+k]+=c*comb(m-j,k)*(-1)**k
    return a

def stop_table(m):
    if m==1: return [(Q(0),[Q(0)]),(Q(1),[Q(1)])]
    p=[Q(0)]*m
    pieces=[(Q(0),p)]
    for j in reversed(range(1,m+1)):
        p=[p[k]-(-1)**j*comb(m,j)*comb(m-1,k)*(-j)**k for k in range(m)]
        pieces.append((Q(1,j),p))
    require(p==[1]+[0]*(m-1),'CDF')
    return pieces

def recurse(m,U,A,t):
    # F(u)=-int_u^infty U(s)/s^(m+1) ds, stored as u^m F(u).
    rev=[]
    for u,p in reversed(U):
        q=[p[j]/(j-m) for j in range(m)]+[Q(0)]
        if rev:
            z,right=rev[-1]
            q[m]+=(evaluate(right,z)-evaluate(q,z))/z**m
        rev.append((u,q))
    F=rev[::-1]
    # Integral from x to 1 of the payoff at a fresh record times
    # (1-z)^(m-1); the cut t belongs to the proposed policy.
    bounds=sorted({t}|{a/(1+a) for a,_ in A+U})
    tail=[]
    end=Q(1)
    for v in reversed(bounds):
        p=lift(piece(A if v>=t else U,v/(1-v)),m-1)
        q=[Q(0)]+[-a/(j+1) for j,a in enumerate(p)]
        q[0]=(evaluate(tail[-1][1],end) if tail else Q(0))-evaluate(q,end)
        tail.append((v,q))
        end=v
    tail.reverse()
    new=[]
    for x in sorted(set(bounds)|{u for u,_ in U if u<1}):
        plus=lift(piece(F,x/(1-x)),m)
        minus=piece(F,x)
        rest=piece(tail,x)
        new.append((x,[m*(a-b+c) for a,b,c in zip(plus,minus,rest)]))
    new.append((Q(1),[Q(0)]*(m+1)))
    for (_,p),(x,q) in zip(new,new[1:]):
        require(evaluate(p,x)==evaluate(q,x),'continuity')
    return new

def spacing(part):
    require(set(part)=={'cuts','values'} and len(part['cuts'])==N-1
            and len(part['values'])==N,'missing cases')
    U=[(Q(0),[Q(1)]),(Q(1),[Q(0)])]
    error=Q(0)
    for m in range(1,N+1):
        v=part['values'][m-1]
        a=U[0][1][0]
        require(type(v)==int and abs(P*a-v)+P*error<Q(1,2),
                'wrong rounded probability at n='+str(m))
        if m==N: break
        b=part['cuts'][m-1]
        require(type(b)==int and 0<b<10**24,'cut')
        t=Q(b,10**24)
        r=t/(1-t)
        A=stop_table(m)
        if m==1: require(t==Q(1,2),'two spacings')
        else:
            residual=abs(evaluate(piece(A,r),r)-evaluate(piece(U,r),r))
            require(residual<Q(1,10**20),'Bellman residual')
            # Certify true optimal cuts by two signs, with earlier error.
            for sign in (-1,1):
                x=t+sign*Q(1,10**17)
                require(0<x<1,'cut endpoints')
                u=x/(1-x)
                require(sign*(evaluate(piece(A,u),u)-evaluate(piece(U,u),u))>error,
                        'cut bracket')
            error+=residual
        U=recurse(m,U,A,t)
    cuts=part['cuts']
    require(all(a-b>2*10**7 for a,b in zip(cuts,cuts[1:])),'ordered cuts')
    require(all(a-2*b+c>4*10**7 for a,b,c in zip(cuts,cuts[1:],cuts[2:])),
            'cut second differences')
    return part['values']

def independent(part):
    require(set(part)=={'cuts','values'} and len(part['cuts'])==N-1
            and len(part['values'])==N,'missing cases')
    center=[Q(1,n) for n in range(1,N+1)]
    prev=0
    for m,cut in enumerate(part['cuts'],1):
        l,h=pair(cut)
        require(l>prev,'first exceedance condition')
        def gain(x):
            return x**m-sum(comb(m,k)*x**(m-k)*(1-x)**k/k for k in range(1,m+1))
        require(gain(l)<=0<=gain(h),'Bellman signs')
        prev=h
        for n in range(m+1,N+1):
            # Integral of u^(n-1-k) (1-u)^k by parts
            mass=(1-l**n)/n
            center[n-1]+=mass
            for k in range(1,m+1):
                mass=(k*mass-l**(n-k)*(1-l)**k)/(n-k)
                center[n-1]-=comb(m,k)*mass/k
    for i,s in enumerate(part['values']):
        require(type(s)==int and abs(P*center[i]-s)+P*Q(i,D)<Q(1,2),
                'wrong rounded probability at n='+str(i+1))
    return part['values']

def benchmark(d):
    a,b=pair(d['c'])
    def J(x): return sum(x**i/(factorial(i)*i) for i in range(1,61))
    require(J(a)+Q(2,factorial(61))<1<J(b),'limit cut')
    # For integration use shorter outward-rounded endpoints.
    q=10**14
    l=Q(a*q//1,q)
    u=Q(b*q//1+1,q)
    def exp20(x): return sum(x**k/factorial(k) for k in range(21))
    def loglo(x):
        y=(x-1)/(x+1)
        return 2*sum(y**k/k for k in range(1,42,2))
    def e1(x):
        return 5*loglo(Q(2))+loglo(1/x)+sum(
            ((-32)**k-(-x)**k)/(k*factorial(k)) for k in range(1,151))
    require(Q(1,2)<l<u<1 and Q(32**151,151*factorial(151))<Q(1,10**18)
            and 3*Q(1,3)**43<Q(1,10**19) and Q(2,factorial(21))<Q(1,10**18),
            'Taylor remainder checks')
    # exp(-32)/32 < 10^-13 by e > 5/2
    require(Q(2,5)**32/32<Q(1,10**13),'tail check')
    el=exp20(l)
    eh=exp20(u)+Q(1,10**18)
    low=e1(u)-Q(1,10**12)
    high=e1(l)+Q(1,10**12)
    require(0<low<high and el>1+u,'positive factors')
    require(d['limit']==[5801642,5801643] and
            Q(d['limit'][0],10**7)<1/eh+(el-1-u)*low and
            1/el+(eh-1-l)*high<Q(d['limit'][1],10**7),'limit value')

def main(d):
    require(set(d)=={'c','limit','spacing','iid'},'format')
    benchmark(d)
    s=spacing(d['spacing'])
    v=independent(d['iid'])
    require(s[:2]==[P,P] and v[:2]==[P,3*P//4] and s[2]==(20*P+10)//21,'anchors')
    # Exact two- and three-spacing Bellman checks without perturbed cuts.
    two=recurse(1,[(Q(0),[Q(1)]),(Q(1),[Q(0)])],stop_table(1),Q(1,2))
    a2=stop_table(2)
    r=Q(3,4)
    require(evaluate(piece(two,r),r)==evaluate(piece(a2,r),r)
            and two[0][1][0]==1 and recurse(2,two,a2,Q(3,7))[0][1][0]==Q(20,21),
            'exact small cases')
    gap=[a-b for a,b in zip(s,v)]
    require(min(gap[1:])>1 and gap[2]>gap[1]+2 and
            all(a>b+2 for a,b in zip(gap[2:],gap[3:])) and
            all(a>b+1 for a,b in zip(s[1:],s[2:])),'pattern')
    def convex(seq,margin):
        return all(a-2*b+c>margin for a,b,c in zip(seq,seq[1:],seq[2:]))
    require(convex(s[1:],2) and convex(v,2) and convex(gap[4:],4),'second differences')
    for n,(a,b) in enumerate(zip(s,v),1):
        # iid limit estimate, with rounding and certified limit enclosure
        require(2*b-1>2*5801643*10**8 and n*(2*b+1-2*5801642*10**8)<2*P,
                'iid sandwich')
        print(n,a,b,a-b)
    print('PASS: n, spacing, iid, difference of rounded values (scale 10^15)')

if __name__=='__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'certificate.json') as src:
        main(json.load(src))
