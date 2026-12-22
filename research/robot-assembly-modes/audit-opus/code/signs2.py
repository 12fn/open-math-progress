"""Exact all-real certificate, second form: separators come from numerical solutions (untrusted), signs of integer E are exact."""
import sys,time; from exact import *; from fractions import Fraction
sys.set_int_max_str_digits(0)
def cert(name,C,r,t,guess):
    t0=time.time(); e=E(C,r,t); d=len(e)-1; t1=time.time()-t0
    x=sorted(guess); assert len(x)==d
    pts=[Fraction(0)]+[(a+b)/2 for a,b in zip(x,x[1:])]+[2*x[-1]+1]; sg=[]
    for q in pts:
        a,b=q.numerator,q.denominator; h=0;pb=1
        for c in reversed(e): h=h*a+c*pb; pb*=b
        sg.append((h>0)-(h<0))
    print(name,'degree',d,'elimination',round(t1,1),'s; exact sign changes',sum(a*b<0 for a,b in zip(sg,sg[1:])),'of',d,round(time.time()-t0,1),'s',flush=True)
if sys.argv[1]=='paper':
    from hc import *
    for n in (3,4,5):
        k=4 if n==5 else 3;p,d,l=T[n]
        CC=[(complex(x,y),complex(x,-y)) for x,y in p]
        R=solve(n,cyc(n),CC,[x*x+0j for x in d],[x*x+0j for x in l],seed=2)
        g=[]
        for z in R['sols']:   # z=a-coordinate of X_1-C_1
            u=complex(z[0]); X=CC[0][0]+u; Y=CC[0][1]+d[0]**2/u
            g.append(Fraction(((X-CC[1][0])*(Y-CC[1][1])).real)*10**(2*k))
        cert(f'paper n={n}',[G(dec(x,k),dec(y,k)) for x,y in p],[dec(x,k)**2 for x in d],[dec(x,k)**2 for x in l],g)
else:
    sys.path.insert(0,'../..'); import real_examples as re
    for n in map(int,sys.argv[2:]):
        D=re.DATA[n];k=10**15;C=[G(0,0)]
        for x,y in D[:-1]: C.append(C[-1]-G(x*k,y*k))
        t=[(x*x+y*y)*k*k+(10**10 if i==0 else 1) for i,(x,y) in enumerate(D)]
        K=re.SCALE;a,b=[v*(K//10**6) for v in D[0]]
        g=[Fraction((a+p[0][0])**2+(b+p[0][1])**2,K*K)*10**42 for p in re.generate(n)]
        cert(f'author n={n}',C,[10**42]*n,t,g)
