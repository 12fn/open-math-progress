"""Full census recheck with own arithmetic (all 485), plus calibration on the 3703 non-interval rows."""
from load import rows
from ind import *
import collections,csv,sys
C=json.load(open('../certificates.json'));CS={r['name']:r for r in csv.DictReader(open('../results.csv'))}
R={r['name']:r for r in rows() if r['name']!='Name'}
def minor(H,i,j=None):
    j=i if j is None else j
    return bdet([[x for b,x in enumerate(r) if b!=j] for a,r in enumerate(H) if a!=i])
def val(x,p):
    e=0
    while x%p==0:x//=p;e+=1
    return e
def leg(a,p):return pow(a%p,(p-1)//2,p)
def primes(n):
    q=2;o=[]
    while n>1:
        if n%q==0:o.append(q);n//=q
        else:q+=1
        while o and n%o[-1]==0:n//=o[-1]
    return o
def gsum(V):
    n=len(V);tot=0
    m=[sum((V[i][j]&1)<<j for j in range(n)) for i in range(n)]
    for x in range(1<<n):
        q=0
        for i in range(n):
            if x>>i&1:q^=bin(m[i]&x).count('1')&1
        tot+=1-2*q
    return tot
def poly_ok(A,k):
    # exact: det(tA-A^T)=t^k as polynomials; degree<=2k: evaluate at 2k+1 points (distinct from author's symmetric range)
    n=len(A);assert n==2*k
    return all(bdet([[t*A[i][j]-A[j][i] for j in range(n)] for i in range(n)])==t**k for t in range(2,2*k+3))
def lower_annulus(H,g,s):
    """own scan: any odd prime of odd exponent with nonsquare (-1)^g*minor -> ordinary annulus obstruction;
       even exponent -> cyclic obstruction"""
    D=abs(bdet(H));o=[];c=[]
    if D==0:return o,c
    for p in primes(D):
        if p==2:continue
        for i in range(len(H)):
            m=minor(H,i)
            if m%p and leg((-1)**g*m,p)==p-1:
                (o if val(D,p)%2 else c).append((p,i,m))
    return o,c
if __name__=='__main__':
    st=collections.Counter()
    methods=collections.defaultdict(set)
    for name,c in C.items():
        r=R[name];V=c['V'];p=PD(r);H=sym(V);a,b,z=inertia(H);s=a-b;n=len(V);k=int(r['components']);g=(n+1-k)//2
        nb,w=J(r['braid_notation']);VB=braidV(nb,w);HB=sym(VB);gb=(len(VB)+1-k)//2
        assert same_alex(p.alex,lambda t:valex(VB,t));ib=inertia(HB);assert ib[2]==z and abs(ib[0]-ib[1])==abs(s)
        st['braid sig sign',(ib[0]-ib[1])==s]+=1
        # upper
        B=c['basis'];q=len(B)//2
        A=[[sum(x[i]*V[i][j]*y[j] for i in range(n) for j in range(n)) for y in B] for x in B]
        assert len(B)%2==0 and poly_ok(A,q)
        up=g-q;assert up==c['cyclic']==int(CS[name]['gZ_and_galg'])
        lo_sig=max(0,-(-(abs(s)+z+1-k)//2))
        proper=all(sum(x)%2==0 for x in p.lk)
        arf=proper and p.fuse_arf()==1
        gs=gsum(VB)<0 if len(VB)<=16 else None
        gs0=gsum(V)<0
        assert gs in(None,gs0) and gs0==arf,(name,gs,gs0,arf)
        meth=set()
        if lo_sig==up:meth.add('sig')
        if arf and up==1:meth.add('arf')
        if k==2:
            o,cy=lower_annulus(H,g,s);ob,cb=lower_annulus(HB,gb,s)
            assert bool(o)==bool(ob) and bool(cy)==bool(cb),(name,o,ob,cy,cb)
            assert {x[0] for x in o}=={x[0] for x in ob}
            if o and up==1:meth.add('minor')
            if cy and up==1:meth.add('cyclic')
            if z==1 and up==1:
                for HH in(H,HB):
                    ms=[abs(minor(HH,i)) for i in range(len(HH))];ns=any(int(x**.5+.5)**2!=x for x in ms)
                    if ns:meth.add('singular')
                    
        t=c['lower'][0]
        methods[frozenset(meth)].add(name)
        ok={'sharp':'sig','sig':'sig','arf':'arf','minor':'minor','cyclic':'cyclic','singular':'singular'}.get(t)
        if ok and ok not in meth:print('NOT CONFIRMED',name,t,meth)
        if t=='sharp':assert up==int(r['topological_four_genus'][1])
        if len(meth)<=1:st['only one method',t]+=1
        # consistency with LinkInfo s invariant/arf fields
        st['LI arf',r.get('arf_invariant'),arf]+=1
        st['type',t]+=1
    print(st)
    for m,x in methods.items():print(set(m),len(x),sorted(x)[:6])
    # calibration
    st=collections.Counter()
    for name,r in R.items():
        if name in C:continue
        t=int(r['topological_four_genus']);k=int(r['components']);p=PD(r)
        try:nb,w=J(r['braid_notation'])
        except Exception:st['nobraid']+=1;continue
        V=braidV(nb,w);H=sym(V);a,b,z=inertia(H);g=(len(V)+1-k)//2
        if g<0 or not same_alex(p.alex,lambda t:valex(V,t)):st['skip']+=1;continue
        lo=max(0,-(-(abs(a-b)+z+1-k)//2))
        if lo>t:print('SIG VIOL',name,lo,t)
        proper=all(sum(x)%2==0 for x in p.lk)
        ar=p.fuse_arf() if proper else 0
        if ar and t==0:print('ARF VIOL',name)
        if k==2:
            o,cy=lower_annulus(H,g,a-b)
            if o and t==0:print('MINOR VIOL',name,o)
            st['minor fires',bool(o),'t',min(t,1)]+=1
            st['cyc fires',bool(cy),'t',min(t,1)]+=1
            if z==1:
                ns=any(int(abs(minor(H,i))**.5+.5)**2!=abs(minor(H,i)) for i in range(len(H)))
                if ns and t==0:print('SING VIOL',name)
                st['sing',ns,min(t,1)]+=1
        st['arf',ar,min(t,1)]+=1
    print(st)
