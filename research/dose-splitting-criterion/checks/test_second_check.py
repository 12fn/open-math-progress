"""Certifies the examples with second_check.py, then plants errors in the problem and in the program.
Every altered problem must be refused; every altered program must disagree with a separate floating-point solution
(scipy DOP853) at a point or leave a sample point outside a cell enclosure, or fail one of the two tests of rigour in
rigorous(). Those two were added after the referee found three losses of rigour that the other tests did not notice.
Usage: test_second_check.py"""
import sys, pathlib, types
import numpy as np
from scipy.integrate import solve_ivp
HERE=pathlib.Path(__file__).resolve().parent; SRC=(HERE/'second_check.py').read_text()
sys.path.insert(0,str(HERE)); import second_check as S
def fl(c,D):
    r,g,al=[np.array([float(eval(x)) if isinstance(x,str) else x for x in v])/1e5 for v in c[:3]];be=al/3;y=np.array([c[3][0],c[3][1]])/c[3][2];l=.02
    def f(t,y,a,s0): return [(r[i]*(1-y[0]-y[1])-g[i]-al[i]*a-2*be[i]*a*a*(t-s0))*y[i]+g[1-i]*y[1-i] for i in (0,1)]
    for t0,t1,a in ((0,l,D[0]/l),(l,1,0),(1,1+l,D[1]/l),(1+l,c[4],0)):
        y=solve_ivp(f,(t0,t1),y,method='DOP853',rtol=1e-12,atol=1e-15,args=(a,t0)).y[:,-1]
    return y
REF={}
def agrees(M):
    arb=M.arb
    for k,c in S.CASES.items():
        q=M.setup(c)
        for D in ((1.25,1.375),(0.,2.),(2.,1.)):
            n=M.cell(q,[arb(d) for d in D],[arb(d) for d in D],(0,0),0)
            ref=REF.setdefault((k,D),fl(c,D))
            if n is None or any(abs(float(n[i].mid())-ref[i])>2e-8+1e-9 or float(n[i].rad())>1e-6 for i in (0,1)): return False
        for ed,at in ((0,lambda u:(0,u)),(1,lambda u:(u,0)),(2,lambda u:(u,3-u))):
            u,w=1.5,1/64; a=[arb(x) for x in at(u)]; b=[arb(x)+arb(0,w if d else 0) for x,d in zip(at(u),((0,1),(1,0),(1,1))[ed])]
            n=M.cell(q,a,b,((0,1),(1,0),(1,-1))[ed],w)
            if n is None: return False
            for x in (u-w,u,u+w):
                ref=REF.setdefault((k,ed,x),fl(c,at(x)))
                if any(abs(ref[i]-float(n[i].mid()))>float(n[i].rad())+1e-9 for i in (0,1)): return False
            lo,hi=REF[k,ed,u-w],REF[k,ed,u+w]      # and the enclosure is not wastefully wide
            if any(float(n[i].rad())>3*abs(hi[i]-lo[i])+1e-4 for i in (0,1)): return False
    return True
def rhs(q,D,sc):
    r,g,al,be=[[float(x) for x in q[n]] for n in ('r','g','al','be')]
    return lambda t,y:[(sc*(r[i]*(1-y[0]-y[1])-g[i])-D*(al[i]+2*be[i]*D*t))*y[i]+sc*g[1-i]*y[1-i] for i in (0,1)]
def rigorous(M):
    """1. The box used for the remainder of a Taylor step must contain the solution and the time during the whole step.
    Long steps are included, for which the first guess of the box is too small. The program may give up (None), not err.
    2. If the start is known only up to 1/1000, the result must contain the solutions from the extreme starts."""
    arb=M.arb; keep=M.series; calls=[]
    def spy(q,v,Z,s0,D,dD,sc,n): calls.append((list(v),s0,n)); return keep(q,v,Z,s0,D,dD,sc,n)
    steps=[(1.,h,0.,y) for h in (.25,.5,1.,2.,4.) for y in ((.001,.002),(.05,.9))]+[(.02,h,D,(.5,.3)) for h in (1/32,1/16) for D in (1.,3.)]
    M.series=spy
    try:
        for case in ('E1','E3'):
            q=M.setup(S.CASES[case])
            for sc,h,D,y0 in steps:
                calls.clear()
                if M.flow(q,[arb(v) for v in y0],[],arb(0),h,arb(D),arb(0),arb(sc),M.P) is None: continue
                B,sb,n=calls[-1]; assert n==M.P+1; ts=[0,h/4,h/2,3*h/4,h]
                y=solve_ivp(rhs(q,D,sc),(0,h),y0,method='DOP853',t_eval=ts,rtol=1e-12,atol=1e-14).y
                if not all(sb.contains(arb(t)) for t in ts): return False
                if any(abs(y[i,k]-float(B[i].mid()))>float(B[i].rad())+1e-11 for i in (0,1) for k in range(5)): return False
    finally: M.series=keep
    D=(1.25,1.375)
    for case in ('E2','E3'):
        c=S.CASES[case]; q=M.setup(c); n0=[c[3][i]/c[3][2] for i in (0,1)]
        q['n0']=[arb(v,1e-3*v) for v in n0]; n=M.cell(q,[arb(d) for d in D],[arb(d) for d in D],(0,0),0)
        if n is None: return False
        for a,b in ((-1,-1),(1,1),(1,-1),(-1,1)):
            ref=fl(c[:3]+((n0[0]*(1+a/1e3),n0[1]*(1+b/1e3),1),)+c[4:],D)
            if any(abs(ref[i]-float(n[i].mid()))>float(n[i].rad())+1e-10 for i in (0,1)): return False
    return True
def covers(M):
    """The jobs must cover [0,3] on all three edges, and a cell must be handed over with its whole range of amounts."""
    arb,pool,cell=M.arb,M.Pool,M.cell; jobs=[]; got=[]
    class Fake:
        def __enter__(self): return self
        def __exit__(self,*a): return False
        def imap_unordered(self,f,j): jobs.extend(j); return iter(())
    M.Pool=lambda n:Fake()
    try:
        M.certify(M.CASES['E2'],1,False); M.cell=lambda q,Dc,D,dD,w,NW=32: got.append((D,w))
        for ed,at in ((0,lambda u:(0,u)),(1,lambda u:(u,0)),(2,lambda u:(u,3-u))):
            end=0
            for u,l in sorted((u,l) for _,e,u,l in jobs if e==ed):
                if u>end: return False
                end=max(end,u+l)
            if end<3: return False
            M.edge_cell(M.setup(M.CASES['E2']),ed,.5,.25); D,w=got[-1]
            if w<.125 or not all(D[i].contains(arb(at(u)[i])) for u in (.5,.625,.75) for i in (0,1)): return False
    finally: M.Pool,M.cell=pool,cell
    return True
def alt(case,**kw):
    names=['r','g','al','n0','T','pt','p','bd']; c=list(S.CASES[case])
    for a,v in kw.items(): c[names.index(a)]=v
    return tuple(c)
BAD=[('E2',dict(bd=28731)),('E2',dict(pt=(0,2100))),('E2',dict(pt=(100,100))),('E2',dict(p=(1,0))),('E2',dict(T=2)),
 ('E2',dict(g=(5000,30000))),('E1',dict(bd=8787000)),('E1',dict(pt=(1500,1500))),('E1',dict(al=(3600,390000))),
 ('E1',dict(r=(3460,3200),bd=8750000)),('E3',dict(bd=9034000)),('E3',dict(T=2))]
PROG=[("sc*(r[i]-g[i])","sc*(r[i]-g[1-i])"),
 ("k1=[-2*be[i]*D*D","k1=[-be[i]*D*D"),("d0=[-dD*(al[i]+4*","d0=[-dD*(al[i]+2*"),("+gs[1-i]*X[1-i][k]","+gs[i]*X[1-i][k]"),
 ("fmpq(49,50)","fmpq(48,50)"),("fmpq(1,50)","fmpq(1,40)"),("(4*(q['T']-2))","(4*(q['T']-1))"),("new.append(f/(k+1))","new.append(f/(k+2))"),
 ("Q(v,3*u)","Q(v,2*u)"),("rs[i]*sum((X[i][j]*S","rs[1-i]*sum((X[i][j]*S"),("J[4+i]*z[1]+J[6+i]","J[4+i]*z[1]"),
 ("if fl:","if not fl:"),("(s0+arb(h/2) if j is not None else O,h/2,j,sc),","")]
RIGOUR=[("if all(B[i].contains(N[i]) for i in range(n)): break","break"),   # no check of the a priori box
 ("H=arb(h/2,h/2)","H=arb(h/2,h/4)"),                                     # the box covers only part of the step
 ("e=[m[i]-c[i] for i in (0,1)]","e=[arb(0),arb(0)]")]                    # the centring error is dropped
COVER=[("for i in range(48) for ed","for i in range(40) for ed"),          # the end of each edge is left out
 ("U=arb(u+w,w)","U=arb(u+w,w/2)")]                                         # only half of each cell is enclosed
if __name__=='__main__':
    assert covers(S); assert agrees(S); print('second_check.py agrees with DOP853 at',3*len(S.CASES),'points and on as many cells')
    assert rigorous(S); print('second_check.py passes the two tests of rigour')
    for k in S.CASES:
        print(k); assert S.certify(S.CASES[k])
    for k,(case,kw) in enumerate(BAD):
        ok=S.certify(alt(case,**kw),verbose=False)
        assert not ok,('NOT REFUSED',case,kw); print('refused:',case,kw)
    for a,b in PROG:
        assert SRC.count(a)>=1,a
        M=types.ModuleType('alt'); exec(compile(SRC.replace(a,b),'alt','exec'),M.__dict__)
        assert not agrees(M),('NOT NOTICED',a,b); print('noticed:',a,'->',b)
    for a,b in RIGOUR:
        assert SRC.count(a)==1,a
        M=types.ModuleType('alt'); exec(compile(SRC.replace(a,b),'alt','exec'),M.__dict__)
        assert not rigorous(M),('NOT NOTICED',a,b); print('noticed:',a,'->',b)
    for a,b in COVER:
        assert SRC.count(a)==1,a
        M=types.ModuleType('alt'); exec(compile(SRC.replace(a,b),'alt','exec'),M.__dict__)
        assert not covers(M),('NOT NOTICED',a,b); print('noticed:',a,'->',b)
    print('ALL TESTS PASSED:',len(S.CASES),'certified,',len(BAD),'altered problems refused,',len(PROG)+len(RIGOUR)+len(COVER),'altered programs noticed')
