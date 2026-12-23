"""Second program for the certified examples, written separately from edge_enclosure.cpp.
Differences: python-flint (Arb balls, 80 bits) instead of home-made double intervals; the variables are n1, n2
themselves (a quadratic field) instead of their logarithms; other step sizes and orders.
It bounds e = p.n(T) at one interior point from above and on the three edges of {D1,D2>=0, D1+D2<=3} from below.
Method on an edge cell: a tight midpoint trajectory m, plus z = dn/du enclosed over the whole cell, so
n(u) lies in m + [-w,w] z (mean value theorem), intersected with a direct enclosure. Error balls are moved by the flow Jacobian. Taylor steps with Picard boxes.
Needs: pip install python-flint.   Usage: second_check.py E1|E2|E3|R1|R2 [processes]"""
import sys
from multiprocessing import Pool
from flint import arb, fmpq, ctx
ctx.prec=80
def Q(a,b=1):
    if isinstance(a,str): x,y=a.split('/'); return arb(fmpq(int(x),int(y)*b))
    return arb(fmpq(a,b))
# r, g, alpha in units of 1e-5; beta=alpha/3; n(0) numerators and denominator; T; point*1000; weights; bound*1e7
CASES=dict(
 E2=((14000,34500),(5,1100),(27000,99000),(1100,5,1105),31,(1287,1409),(0,1),28600),
 E1=((34600,3200),(1,3),(390000,3600),(3,1,4),51,(1230,1350),(1,1),8760000),
 # R1 and R2 were found by an AI referee of the earlier page (../../two-window-treatment-split); they are rechecked here
 R1=((15000,34000),(40,1200),(30000,99000),(30,1,31),31,(1274,1417),(0,1),217500),
 R2=((77000,5800),('1/1','17/10'),(450000,3000),(17,10,27),31,(1223,1154),(1,1),8990000),
 E3=((100000,8000),(1,3),(390000,6600),(3,1,4),20,(1347,1352),(1,1),9000000))
P=9
def setup(c):
    r,g,al,n0,T,pt,p,bd=c; u=10**5
    return dict(r=[Q(v,u) for v in r],g=[Q(v,u) for v in g],al=[Q(v,u) for v in al],be=[Q(v,3*u) for v in al],
      n0=[Q(n0[0],n0[2]),Q(n0[1],n0[2])],T=T,pt=[Q(v,1000) for v in pt],p=p,bd=Q(bd,10**7),DM=3)
def series(q,v,Z,s0,D,dD,sc,n):
    """Taylor coefficients in time of (x,y) and of variation vectors Z=[(zx,zy,flag)]; dose rate D(al+2 be D (s0+t)) in a
    window of unit scaled length. flag 1: the vector also carries the derivative of the dose, dD."""
    r,g,al,be=q['r'],q['g'],q['al'],q['be']; O=arb(0)
    k0=[sc*(r[i]-g[i])-D*(al[i]+2*be[i]*D*s0) for i in (0,1)]; k1=[-2*be[i]*D*D for i in (0,1)]
    d0=[-dD*(al[i]+4*be[i]*D*s0) for i in (0,1)]; d1=[-4*be[i]*D*dD for i in (0,1)]; rs=[sc*a for a in r]; gs=[sc*a for a in g]
    X=[[v[0]],[v[1]]]; V=[[[z[0]],[z[1]]] for z in Z]
    for k in range(n):
        S=[X[0][j]+X[1][j] for j in range(k+1)]; new=[]
        for i in (0,1):
            f=k0[i]*X[i][k]-rs[i]*sum((X[i][j]*S[k-j] for j in range(k+1)),O)+gs[1-i]*X[1-i][k]
            if k: f+=k1[i]*X[i][k-1]
            new.append(f/(k+1))
        nv=[]
        for z,(_,_,fl) in zip(V,Z):
            for i in (0,1):
                h=k0[i]*z[i][k]+gs[1-i]*z[1-i][k]-rs[i]*sum((z[i][j]*S[k-j]+X[i][j]*(z[0][k-j]+z[1][k-j]) for j in range(k+1)),O)
                if k: h+=k1[i]*z[i][k-1]
                if fl:
                    h+=d0[i]*X[i][k]
                    if k: h+=d1[i]*X[i][k-1]
                nv.append(h/(k+1))
        for i in (0,1): X[i].append(new[i])
        for t,z in enumerate(V): z[0].append(nv[2*t]);z[1].append(nv[2*t+1])
    return X+[w for z in V for w in z]
def flow(q,v,Z,s0,h,D,dD,sc,P):
    """one Taylor step for (x,y) and the vectors Z, started from the box v; None if no Picard box is found"""
    fl=[z[2] for z in Z]; pack=lambda B:(B[:2],[(B[2+2*t],B[3+2*t],f) for t,f in enumerate(fl)])
    v0=list(v)+[a for z in Z for a in z[:2]]; n=len(v0)
    c=series(q,*pack(v0),s0,D,dD,sc,P); H=arb(h/2,h/2); hb=arb(h); sb=s0+H
    B=[v0[i]+H*c[i][1]*arb(1,.5)+arb(0,1e-12)+arb(0,.05*h)*(abs(c[i][1])+abs(v0[i])) for i in range(n)]
    for _ in range(12):
        d=series(q,*pack(B),sb,D,dD,sc,1); N=[v0[i]+H*d[i][1] for i in range(n)]
        if all(B[i].contains(N[i]) for i in range(n)): break
        B=[b.union(a) for b,a in zip(B,N)]; B=[b+arb(0,.2)*b.rad() for b in B]
    else: return None
    R=series(q,*pack(B),sb,D,dD,sc,P+1); out=[]
    for i in range(n):
        a=R[i][P+1]
        for k in range(P,-1,-1): a=a*hb+c[i][k]
        if not a.is_finite(): return None
        out.append(a)
    return out
def cell(q,Dc,D,dD,w,NW=32):
    """n(T) over the cell; Dc midpoint doses, D cell doses, dD their derivative in u (0 or +-1), w half width (0: a point).
    Each step: the flow Jacobian J over the current box and the forced part of z come from one run on the box.
    The midpoint trajectory is moved as flow(exact centre) + J*(its error ball), z as J z + forced part."""
    m=list(q['n0']); b=list(m); z=[arb(0),arb(0)]; one=arb(1); gs=arb(fmpq(49,50)); W=arb(0,w); O=arb(0); plan=[]
    for h in (0,1):
        plan+=[(arb(i)/NW,1/NW,h,one*fmpq(1,50)) for i in range(NW)]
        plan+=[(O,s,None,gs) for s in [1/16]*2+[1/8]*7]
    plan+=[(O,1/4,None,one)]*(4*(q['T']-2))
    plan.reverse()
    while plan:
        s0,h,j,sc=plan.pop()
        dc,dd,dv=(Dc[j],D[j],arb(dD[j])) if j is not None else (O,O,O)
        c=[a.mid() for a in m]; p=flow(q,c,[],s0,h,dc,O,sc,P)
        J=flow(q,b,[(one,O,0),(O,one,0),(O,O,1)],s0,h,dd,dv,sc,P-3)
        if p is None or J is None:            # no Picard box: halve this step (steps are dyadic, so this is exact)
            if h<1e-4: return None
            plan+=[(s0+arb(h/2) if j is not None else O,h/2,j,sc),(s0,h/2,j,sc)]; continue
        e=[m[i]-c[i] for i in (0,1)]
        m=[p[i]+J[2+i]*e[0]+J[4+i]*e[1] for i in (0,1)]
        z=[J[2+i]*z[0]+J[4+i]*z[1]+J[6+i] for i in (0,1)]
        b=[J[i].intersection(m[i]+W*z[i]) for i in (0,1)]
    return b
def lower(q,n): return (q['p'][0]*n[0]+q['p'][1]*n[1])
def edge_cell(q,ed,u,l):
    w=l/2;c=arb(u+w);U=arb(u+w,w);O=arb(0)
    if ed==0:a=([O,c],[O,U],(0,1))
    elif ed==1:a=([c,O],[U,O],(1,0))
    else:a=([c,3-c],[U,3-U],(1,-1))
    n=cell(q,*a,w)
    return n is not None and bool(lower(q,n)>q['bd'])
def job(a):
    """all of [u,u+l] on one edge, by bisection; returns (ok, cells)"""
    case,ed,u,l=a;q=setup(case);st=[(u,l)];n=0
    while st:
        u,l=st.pop();n+=1
        if edge_cell(q,ed,u,l): continue
        if l<2e-4: return (False,n,ed,u)
        st+=[(u,l/2),(u+l/2,l/2)]
    return (True,n,ed,None)
def certify(case,procs=3,verbose=True):
    q=setup(case); n=cell(q,q['pt'],q['pt'],(0,0),0)
    if n is None: return False
    e=lower(q,n)
    if verbose: print('e(point) in',e.str(12))
    if not (e<q['bd'] and all(v>0 for v in q['pt']) and q['pt'][0]+q['pt'][1]<q['DM']): return False
    jobs=[(case,ed,i/16,1/16) for i in range(48) for ed in range(3)]; tot=0
    with Pool(procs) as p:
        for ok,k,ed,u in p.imap_unordered(job,jobs):
            tot+=k
            if not ok:
                if verbose: print('edge',ed,'fails near',u)
                p.terminate(); return False
    if verbose: print('all three edges >',q['bd'].str(12),'cells',tot)
    return True
if __name__=='__main__':
    ok=certify(CASES[sys.argv[1]],int(sys.argv[2]) if len(sys.argv)>2 else 3); print(sys.argv[1],'CERTIFIED' if ok else 'NOT certified')
