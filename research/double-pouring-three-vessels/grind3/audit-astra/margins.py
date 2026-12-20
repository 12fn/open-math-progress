"""Independent numerical stress tests of the analytic proof.
The checks at finite parameters supplement, and do not replace, the arguments
in AUDIT.md for arbitrary exponents."""
from fractions import Fraction as Q
from math import gcd,comb
from collections import Counter

def motion():
    lo=Q(55999,10000)
    assert 5*2**43>2*511**2*(2**26+2)
    assert 5*2**43>511**2*(2**27+2)
    assert 5*2**43>511**2*(2**12+2)
    assert 4*511**2*2**19<5*2**38
    assert Q(83,192)==Q(3,7)+Q(5,1344)
    assert Q(335,768)==Q(3,7)+Q(41,672*8)
    # Compute f at all transient phases at the first several allowable
    # times. For large k test both adverse small-entry signs.
    for t in range(14,60,3):
        for A,margin,end in [(Q(5,168),Q(1,8),[Q(11,24),Q(11,12),Q(5,6),Q(2,3)]),
                             (Q(1,28),Q(16,100),[Q(13,28),Q(13,14),Q(6,7),Q(5,7)]),
                             (Q(41,672),Q(3,10),[Q(47,96),Q(47,48),Q(23,24),Q(11,12)])]:
            beta=Q(5,14)+A/2**t
            assert [beta*2**(t+j)%1 for j in range(4)]==end
            assert beta<Q(35715,100000)
            for k in range(1,t+14):
                T=2**k
                f=(beta*T)%1
                assert beta+f*(lo-Q(1,T))-Q(1,T)>1
                small=beta+(f-1)*(lo-Q(1,T))+Q(1,T)
                pair=beta+(f-Q(1,2))*(lo-Q(1,T))
                if small>=0:
                    assert A==Q(41,672) and k in (t+1,t+2) and small<margin
                if 0<=pair<=1:
                    assert k==t and pair<margin
                    H=8 if A==Q(41,672) else 2
                    assert beta+(f-Q(1,2))*(lo*H-Q(1,T))<0
    assert Q(35715,100000)-Q(49,768)*(lo-Q(1,2048))<0
    for d,b,c in [(lo/96,Q(5833,100000),699),(lo*Q(41,1920),Q(11958,100000),1001)]:
        assert d>b and b*2**23>c*c
    assert Q(11958,100000)*2**42>525000000000
    assert Q(11958,100000)*2**53>2**49
    assert Q(1,10000)*2**66>2**49 and Q(3,5)*2**50>2**49
    print('Motion and additive constants OK')

def early_short():
    # Exact candidate inequality at nu=5. Cover both signs at H=1,
    # full closed angular ranges at greater H. Do not use the paper's
    # cases on d. P=T includes a zero residue.
    count=0
    for f in [10,11,15,19]:
        a=2**f;critical=set()
        for k in range(f,2*f+3):
            t=1<<(k-f);T=a*t
            for d in range(-500,501):
                if not d or (14*t-d)%5 or (t>=16 and t>2*(d&-d)):continue
                m2=(14*t-d)//5
                if not 0<=m2<=2*T:continue
                P=gcd(T,7*t-2*m2)
                if P<T:assert P<=4*abs(d)
                for l in range((3*a//abs(d)).bit_length()):
                    H=1<<l
                    for sign in ([0] if m2%2 else [-1,1]):
                        m=m2//2-int(sign==1)
                        if not 0<=m<T:continue
                        for rho in ({sign} if not l else {0,sign}):
                            E=m-m%P+P*(d>0)
                            bias=(P-1)*T*(d>0)-P*E
                            twice=(m2+2*rho+d*t*H-2*E)*(1 if d>0 else -1)
                            count+=1
                            if twice==0:
                                assert l==0
                                critical.add((t,d,m2,rho,P,E,bias))
                            elif abs(d)<=100:assert twice*8>=t,(f,t,d,l,m,rho,P,E,twice)
                            else:assert twice*10>=t*abs(d)
        assert critical=={(1,4,2,-1,1,2,-2),(1,-1,3,0,1,1,-1),(2,-2,6,1,2,2,-4)}
    print('Short margins and three critical events OK',count)

def density():
    z=Q(41,50);V=2*z+z*z/(1-z)
    assert V**1000<2**2427 and z**1000*2**287>1
    assert 2427*5+287*24<=1826*5+413*24
    z=Q(23,100)
    assert (1+z)**1000<2**299 and (z+z*z)**1000>Q(1,2**1826)
    assert 413*1000+886*311==688546<689000
    # Exhaustive DP on all sums, recording one minimizer per
    # (last rank,sum). A minimizer must obey the no-short-jump rule.
    totals=0
    for k in range(7):
        for m in range(1<<k):
            states={(0,0):(0,())}
            for index in range(6):
                nxt={}
                for (prev,total),(cost,history) in states.items():
                    for r in range(prev,k+1):
                        w=1<<(k-r);left=m-m%w
                        for bit in (0,1):
                            x=left+bit*w
                            key=(r,total+(x<<index))
                            entry=(cost+r,history+((r,x),))
                            if key not in nxt or nxt[key]>entry:nxt[key]=entry
                best={}
                for (_,total),entry in nxt.items():
                    if total not in best or entry<best[total]:best[total]=entry
                totals+=len(best)
                for _,h in best.values():
                    run=0;r0=0
                    for r,x in h:
                        if r!=r0:
                            assert r>r0+run
                            g=k-r
                            assert x==((m>>(g+1))<<(g+1))+(1<<g)
                            run=0
                        r0=r;run+=1
                states=nxt
    print('Count constants and minimum-rank sums OK',totals)

def losses():
    # For each asserted polynomial/exponential comparison at the smallest R.
    R=48
    assert (27*R+1)**2*36<2**(R-1)
    assert (12*R+1)**2*160<2**(2*R-1)
    assert (15*R+1)**2*36<2**(3*R-4)
    assert (22*R+1)**2*720<2**(2*R-1)
    assert ((27*R+1)**2*720)**10<2**(7*R-10)
    assert ((11*R+1)**2*2050*16*3)**10<2**(18*R-10)
    for b,n,d in [(28,63,10),(15,6,1),(16,6,1),(23,6,1),(13,52,10)]:
        assert (b*Q(27183,10000))**d<2**n
        assert comb(b*48,48)**d<2**(n*48)
    z=Q(4,5);V=2*z+z**2/(1-z)
    assert V==Q(24,5) and (2+z/(1-z))/(V-2)<3
    assert 90*7/(2*z*z*V-1)<124
    assert (2*z*z*V)**5<2**22*z**27 and 124*z**31<Q(1,4)
    z=Q(8,9)
    assert Q(87*5,4)*2**14*11*z**29/(20*z*z-1)<2**16
    assert 8*2**16*(20/z**7/64)**R<1
    assert 8*27*R**2*(114*R)**4*16<2**(R+29)
    assert (R+1)**6<2*R**6
    for e in range(12,1025):
        f=e-2;R=f+2*(e-1).bit_length()+30
        assert R<=min(4*e,3*f+34) and R-e>=36
        u=192*((8*R+16)*2**f+4*(R+1)*2**12)
        assert 64*u<2**R
        u=12288*((36*R+64)*2**e+28*(R+1))
        assert 4*u<2**R and 8*6*R*R*2**(e+9)<2**R
        P=(22*R+4)//5
        assert R+P==(27*R+4)//5 and R+P<6*R
        assert (32*R+4)//5==2*R+P
    print('Window, record and tail losses OK')
if __name__=='__main__':
    motion();early_short();density();losses()
