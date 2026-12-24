"""All claims of the induction in proof.md, section 3, in the card game with at most Nmax cards: exact fractions, straight from the definitions of the game.
Usage: check_claims.py seed cases Nmax. For the two runs of verify.sh the counts are compared with the recorded ones."""
import sys,random
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
if len(sys.argv)!=4 or not all(z.isdigit() for z in sys.argv[1:]): sys.exit("usage: check_claims.py seed cases Nmax")
rnd=random.Random(int(sys.argv[1])); cases=int(sys.argv[2]); NM=int(sys.argv[3])
def value(x,y,w,D):
    """w=(s,a,b); returns the list U of values of the first moves"""
    s,a,b=w; p=[s+x*s*a+x*s*b, a+x*s*a+y*a*b, b+x*s*b+y*a*b]
    if not D: return p
    out=[]
    for i in range(3):
        t=F(0)
        for j in range(len(D)):
            z=list(w); z[i]*=D[j]; t+=max(value(x,y,tuple(z),D[:j]+D[j+1:]))
        out.append(p[i]+t/len(D))
    return out
def psi(t): return (1+y*t)/(1+x*t)
def RS(s,a,b): U=value(x,y,(s,a,b),D); return max(U)-U[0]
def RA(o,t,s): U=value(x,y,(s,o,t),D); return max(U)-U[1]
def r0(): return F(rnd.choice([0,1,1,2,3,5,40]),rnd.choice([1,1,2,3,7,40]))
def ge1(): return 1+F(rnd.choice([0,1,2,5,30]),rnd.choice([1,2,3,10]))
def near(v): return v*rnd.choice([1,1,F(9,10),F(1,3),F(99,100)])   # <= v
act={}
EXPECT={('1', '1500', '3'): {'Rule': [1500, 997], 'W': [1500, 736], 'T': [1500, 285], 'S1': [1500, 205], 'S2 large': [1500, 566], 'S2 small': [1500, 165], 'A1': [1500, 586], 'A2': [1500, 174], 'A3': [1500, 174], 'Sp': [1241, 604], 'C1': [1500, 471], 'C2': [1241, 383], 'J': [1102, 451]},
 ('1', '8000', '3'): {'Rule': [8000, 5359], 'W': [8000, 3964], 'T': [8000, 1498], 'S1': [8000, 1109], 'S2 large': [8000, 2961], 'S2 small': [8000, 917], 'A1': [8000, 3033], 'A2': [8000, 933], 'A3': [8000, 933], 'Sp': [6662, 3305], 'C1': [8000, 2544], 'C2': [6662, 2159], 'J': [5833, 2340]}}
def chk(name,small,large):
    assert small<=large,f"claim {name} fails: "+str((x,y,D,small,large)); c=act.setdefault(name,[0,0]); c[0]+=1; c[1]+= small!=large
for _ in range(cases):
    x=r0(); y=x+r0(); N=rnd.randint(0,NM); D=tuple(F(rnd.choice([0,1,1,2,3,9]),rnd.choice([1,2,3,8])) for _ in range(N)); r=r0()
    a=r0(); b=near(a) if rnd.random()<.7 else a*F(rnd.randint(0,9),9); st=a*psi(b)                      # a>=b
    s=rnd.choice([st,near(st),st*ge1(),r0()])
    u=value(x,y,(s,a,b),D); p=value(x,y,(s,a,b),()); lead=[i for i in range(3) if p[i]==max(p)]
    for i in lead: assert u[i]==max(u),"claim Rule fails"
    act.setdefault("Rule",[0,0])[0]+=1; act["Rule"][1]+=min(u)<max(u)
    chk("W",u[2],u[1])
    L,R_=RA(a,b,r*st),RS(st,r*a,b); assert L==R_,"claim T fails"; c=act.setdefault("T",[0,0]); c[0]+=1; c[1]+=L>0
    chk("S1",RS(s*ge1(),a,b),RS(s,a,b)); chk("S2 large",RS(s,a,b),RS(s,a*ge1(),b)); chk("S2 small",RS(s,a,near(b)),RS(s,a,b))
    e=ge1(); chk("A1",RA(a,b,s),RA(a,b,s*e)); chk("A2",RA(a*e,b,s),RA(a,b,s)); chk("A3",RA(a*e,b/e,s),RA(a,b,s))
    if s<=st: chk("J",RA(a,r*b,s),RA(b,r*a,s))
    if b>0:
        m=b*ge1(); Mx=m*ge1(); s1=m*psi(b)*rnd.choice([1,1,ge1()]); chk("Sp",RS(s1,Mx,m),RS(s1,Mx*m/b,b))
    # C1: t from b to a point t2 in [b,a]
    A2=a*rnd.choice([1,ge1(),near(F(1)),r0()]); B1=near(st); B=near(A2*psi(b)) ; t2=rnd.choice([a,(a+b)/2])
    chk("C1",RS(B1,A2,b)-RA(a,b,B),RS(B1,A2,t2)-RA(a,t2,B))
    if b>0:
        # C2 with e in [1, sqrt(a/b)]
        e=1+(min(a/b,F(9))-1)*rnd.choice([F(1,10),F(1,4)]); 
        if e*e*b<=a:
            B1=st*rnd.choice([1,ge1()]); B=A2*psi(b)*rnd.choice([1,ge1()])
            chk("C2",RA(a,b,B)-RS(B1,A2,b),RA(a/e,b*e,B)-RS(B1,A2/e,b*e))
print(f"{cases} cases, N <= {NM}; claim: [checked, strict]"); print(act)
assert set(act)>={"Rule","W","T","S1","S2 large","S2 small","A1","A2","A3","J","Sp","C1","C2"} and all(v[1]>cases//100 for v in act.values())
if tuple(sys.argv[1:]) in EXPECT: assert act==EXPECT[tuple(sys.argv[1:])],"counts"
print("pass")
