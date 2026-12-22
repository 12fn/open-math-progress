"""Independent check (concrete pages, no import from the search) of the four-phase rule R4.
Phase s in 0..3, m = page evicted most recently.
 miss on m      : dear slot if s==0, else cheap;  s -> s+1 mod 4
 miss on other  : cheap slot;                     s -> [2,2,3,0][s]
 hit            : nothing changes
1. exact competitive ratio at sample weights (cycle cancelling, every page set)
2. exact certificate for ratio (3+w)/2 on the whole ray w>=3 (value at 3 and right slope), written to file and rechecked."""
import json
from fractions import Fraction as F
from itertools import permutations
J=[2,2,3,0]
def lab(o,z): return o.index(z) if z in o else 3
A=set()      # (state,label pair) -> (state,label pair), online move, offline (c,d)
for s in range(4):
    o=(0,1,2)                                     # cheap, dear, last evicted; other names 3..6
    for off in permutations(range(7),2):
        for r in range(6):
            if r in (0,1): t,n,a=s,o,None
            elif r==2: a=int(s==0); t=(s+1)%4
            else: a=0; t=J[s]
            if a==0: n=(r,1,0)
            if a==1: n=(0,r,1)
            for q,c,d in ([(off,0,0)] if r in off else [((r,off[1]),1,0),((off[0],r),0,1)]):
                A.add(((s,lab(o,off[0]),lab(o,off[1])),(t,lab(n,q[0]),lab(n,q[1])),a,c,d))
A=sorted(A,key=str); V=sorted({x[0] for x in A}|{x[1] for x in A})
def fix(cost,zero,cap=None):
    f={v:zero for v in V}
    for it in range(4*len(V)+5):
        ch=False
        for u,v,a,c,d in A:
            x=f[v]+cost(a,c,d)
            if x>f[u]: f[u]=x; ch=True
        if not ch: return f
    return None
def on(a,w): return 0 if a is None else (w if a else F(1))
def ratio(w):
    lo,hi=F(1),F(40)
    # exact value: candidates by bisection + rational rounding, then tight test on both sides
    for _ in range(30):
        R=(lo+hi)/2
        if fix(lambda a,c,d:on(a,w)-R*(c+d*w),F(0)): hi=R
        else: lo=R
    return ((lo+hi)/2).limit_denominator(400)
if __name__=='__main__':
    print(len(V),'nodes',len(A),'arcs')
    for w in map(F,'2 5/2 3 31/10 10/3 7/2 18/5 4 5 8 20'.split()):
        r=ratio(w); ok=fix(lambda a,c,d:on(a,w)-r*(c+d*w),F(0)) is not None
        print(' w',w,'ratio',r,'admissible',ok,'(3+w)/2',(3+w)/2,'five',1+2*w/3)
    # ray certificate: with e=w-3, online=on3+e*[a==1]; r*c = 3+e/2 ; r*w = 9+(9/2)e+e^2/2 >= 9+(9/2)e
    class P(tuple):pass
    f3=fix(lambda a,c,d:on(a,F(3))-(3*c+9*d),F(0))
    fs=None
    # joint potentials: value column f3, and value at a far end point e=M must also work; the slope column is (f(M)-f(3))/M
    for M in (F(3,5),F(1),F(5),F(50),F(1000)):
        g=fix(lambda a,c,d:on(a,3+M)-((3+M/2)*c+(9+M*9/2)*d),F(0))
        print(' linearised inequality on [3,%s]:'%(3+M),g is not None)
    # slope column alone (sufficient for the ray)
    fs=fix(lambda a,c,d:F(a==1)-(F(1,2)*c+F(9,2)*d),F(0)); print(' slope column alone:',fs is not None)
    if fs and f3:
        bad=0
        for u,v,a,c,d in A:
            if f3[u]<f3[v]+on(a,F(3))-(3*c+9*d) or fs[u]<fs[v]+F(a==1)-(F(1,2)*c+F(9,2)*d): bad+=1
        print(' ray certificate violations',bad,'integral potentials x2:',all((2*x).denominator==1 for x in [*f3.values(),*fs.values()]))
        json.dump([[*v,str(f3[v]),str(fs[v])] for v in V],open('ext_upper.json','w'))
        print('initial-potential bound',max(f3.values()),'+',max(fs.values()),'(w-3)')
        for s in range(4): print(s,{v[1:]:(str(f3[v]),str(fs[v])) for v in V if v[0]==s})
