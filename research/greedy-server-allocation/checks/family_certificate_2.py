"""Second certificate for the family N >= 60, workloads (4,9,8(N-5)); shares no code with family_certificate.py.
Part 1: N = 60..400, exact integers, no truncation.  Part 2: every N >= 400 through 0 <= eps = 1/N <= 1/400, mpmath
interval arithmetic with adaptive cells.  Works with q(k) = E(S-k)^+ and busy servers at centre 3 = N-k-q(k)."""
import sys,math
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
try: from mpmath import iv
except ImportError: print("missing: the Python package mpmath"); sys.exit(77)
iv.prec=90
CHAIN=[((1,2,3),[(1,3,4),(2,2,4)]),((1,2,2),[(1,3,3),(2,2,3)]),((1,3,2),[(1,2,1),(2,2,2)]),
       ((1,3,1),[(2,3,2),(1,4,2)]),((2,2,1),[(1,3,1)])]          # (c1,c2,N-c3): first beats the others
ALL=sorted({a for a,b in CHAIN}|{x for a,b in CHAIN for x in b})
# ---- part 1
def light_int(N,c1,c2):        # 12^s * (f1*f2)(s), integers, workloads 4 and 9
    g=[1]
    for n in range(1,N+1):
        q,r=divmod(g[-1]*108,min(n,c2)); assert r==0; g.append(q)
    out=[1]
    for s in range(1,N+1): out.append(48*out[-1]+g[s] if c1==1 else 24*out[-1]+g[s]+24*g[s-1])
    return out
exact=0
for N in range(60,401):
    r3=12*8*(N-5); li={(a,b):light_int(N,a,b) for a,b,_ in ALL}; busy={}
    for a,b,k in ALL:
        num=den=0; v=1; l=li[a,b]; W=[]
        for s in range(N+1):
            W.append(l[s]*v); v*=min(N-s,N-k)
        for s in range(N+1): den=den*r3+W[s]; num=num*r3+W[s]*min(N-s,N-k)
        busy[a,b,k]=(num,den)
    for a,bs in CHAIN:
        for b in bs: exact+=1; assert busy[a][0]*busy[b][1]>busy[b][0]*busy[a][1],(N,a,b)
assert exact==341*9
print("part 1: N = 60..400 exact")
# ---- part 2
S0=60; I=iv.mpf
def excess(e,confs):
    u=1/(1-5*e); x=u/2; y=9*u/8; h=y/2
    assert h.b<0.58 and x.b<h.b
    # sum_{s>60} of 2(s+1) s h^s, consecutive ratio h(s+2)/s <= 0.58*63/61 < 0.6
    tail=I([0,(2*62*61*h**61/(1-I('0.6'))).b]); res={}; L={}; V={}
    for a,b,k in confs:
        if (a,b) not in L:
            g=[I(1)]
            for n in range(1,S0+1): g.append(g[-1]*y/min(n,b))
            l=[I(1)]
            for s in range(1,S0+1): l.append(x*l[-1]+g[s] if a==1 else x/2*l[-1]+g[s]+x/2*g[s-1])
            L[a,b]=l
        if k not in V:
            v=[I(1)]
            for s in range(S0): v.append(v[-1]*(1-max(s,k)*e))
            V[k]=v
        w=[p*q for p,q in zip(L[a,b],V[k])]
        res[a,b,k]=k+(sum((s-k)*w[s] for s in range(k+1,S0+1))+tail)/(sum(w)+tail)
    return res
todo=[(0,1,400)]; cells=0; mingap=9.   # cell [i/(400*d), (i+1)/(400*d)] as (i,d,400)
while todo:
    i,d,_=todo.pop(); e=I(i)/(400*d); e=I([e.a,(I(i+1)/(400*d)).b]); r=excess(e,ALL)
    gaps=[float((r[b]-r[a]).a) for a,bs in CHAIN for b in bs]; g=min(gaps); assert len(gaps)==9 and all(map(math.isfinite,gaps))
    if g>0: cells+=1; mingap=min(mingap,g)
    else: assert d<2**16; todo+=[(2*i,2*d,400),(2*i+1,2*d,400)]
assert cells==32 and mingap>0.004,(cells,mingap)
print("part 2: 0 <= eps <= 1/400 in",cells,"cells, smallest certified gap",mingap)
z=excess(I(0),ALL); assert abs(float((z[2,2,2]-z[1,3,2]).mid)-0.0127488)<1e-6 and abs(float((z[1,2,1]-z[1,3,2]).mid)-0.0104155)<1e-6; print("limit eps=0: J(2,2,2)-J(1,3,2) =",float((z[2,2,2]-z[1,3,2]).mid),", J(1,2,1)-J(1,3,2) =",float((z[1,2,1]-z[1,3,2]).mid))
# E(S_o-4)^+ at eps = 1/60, open law (v = 1)
u=I(12)/11; x=u/2; y=9*u/8; g=[I(1)]
for n in range(1,201): g.append(g[-1]*y/min(n,2))
l=[I(1)]
for s in range(1,201): l.append(x*l[-1]+g[s])
t=2*202*201*(y/2)**201/(1-I('0.65')); q=(sum((s-4)*l[s] for s in range(5,201))+t)/sum(l); assert 0.709<q.b<0.71; print("E(S-4)^+ <=",float(q.b))
print("CHECK PASSED")
