# Referee's test of the constructions in PROOF.md, step by step, by direct ray tracing.
import itertools,sys,subprocess,random
D=[(a,b) for a in(-1,0,1) for b in(-1,0,1) if a or b]
def attacks(n,Q,P):
    out=[]
    for (y,x) in Q:
        for dy,dx in D:
            a,b=y+dy,x+dx
            while 1<=a<=n and 1<=b<=n:
                if (a,b) in P: break
                if (a,b) in Q:
                    if (y,x)<(a,b): out.append(((y,x),(a,b)))
                    break
                a+=dy;b+=dx
    return out
def rowsets(n): return [tuple(x+1 for x in range(n) if m>>x&1) for m in range(1<<n) if not m&m<<1]
def place(n,m):
    # reads own C++ enumeration
    r=subprocess.run(['./sq',str(n),str(m),'dump'],capture_output=True,text=True).stdout.split('\n')
    for l in r:
        if not l: continue
        *a,p=map(int,l.split()); yield frozenset((y+1,x+1) for y in range(n) for x in range(n) if a[y]>>x&1),p
def hgaps(row): row=sorted(row); return list(zip(row,row[1:]))
T=lambda Q:frozenset((x,y) for y,x in Q)
stats={}
def bump(k): stats[k]=stats.get(k,0)+1
def test_odd(n,m):
    k=(n+1)//2; d=k*k-m; BB=3*k*k-4*k+1
    for Q,p in place(n,m):
        for tag,q in(('',Q),('T',T(Q))):
            rows={r:[x for y,x in q if y==r] for r in range(1,n+1)}
            oddrow=all(y%2 for y,x in q); oddcol=all(x%2 for y,x in q)
            if oddrow and oddcol:
                P={(y,x) for y in range(2,n,2) for x in range(2,n,2)}
                for r in range(1,n+1,2):
                    P|={(r,a+1) for a,b in hgaps(rows[r])}
                    P|={(a+1,r) for a,b in hgaps([y for y,x in q if x==r])}
                assert not attacks(n,q,P) and len(P)<=BB-2*d; bump('grid')
            elif oddrow:
                R=[r for r in rows if r%2]
                base={(y,x) for y in range(2,n,2) for x in range(1,n+1)}
                for r in R: base|={(r,a+1) for a,b in hgaps(rows[r])}
                assert len(base)==BB-d and not attacks(n,q,base)
                ok=0
                for r in R:
                    for c in rows[r]:
                        if c%2: continue
                        for r2 in(r-2,r+2):
                            if r2 in rows and all(x%2 for x in rows[r2]):
                                P=base-{((r+r2)//2,c+i) for i in(-1,0,1)}
                                assert not attacks(n,q,P),(q,r,c); ok+=1; assert p<=len(P)<BB-2*d
                assert ok; bump('odd rows, shifted')
            elif d==2 and not oddcol:
                e=sum(1 for r in rows if r%2==0 and rows[r]); f=len({x for y,x in q if x%2==0})
                assert all(len(rows[r])<=1 for r in range(2,n,2))
                P={(y,x) for y in range(2,n,2) for x in range(1,n+1)}-q
                for r in range(1,n+1,2): P|={(r,a+1) for a,b in hgaps(rows[r])}
                assert len(P)==BB-2-2*e
                A=attacks(n,q,P); assert len(A)<=e-1
                assert all(a[0]%2==0 and b[0]-a[0]==2 for a,b in A)
                bump('mixed'); assert p<=BB-3-e
                nevcol=[s for s in q if s[1]%2==0]
                if e==1 and len(nevcol)==1:
                    (r,c),=nevcol
                    if r%2:
                        good=bad=0
                        for r2 in(r-1,r+1):
                            if not 1<=r2<=n: continue
                            for h in(c-1,c+1):
                                if (r2,h) in q: continue
                                aa=attacks(n,q,P-{(r2,h)})
                                if aa:
                                    bad+=1
                                    if 'ex' not in stats: stats['ex']=(n,sorted(q),sorted(P),'hole',(r2,h),aa)
                                else: good+=1
                        bump('case A total'); 
                        if bad: bump('case A with a failing permitted hole (leftmost-gap pawns)')
                        assert good
                        # repaired rule: even-row queen E=(s,t). avoid the hole pointing at E
                    else:
                        for r2 in(r-1,r+1):
                            miss=[h for h in range(1,n+1,2) if h not in rows[r2]]; assert miss
                            for h in miss: assert not attacks(n,q,P-{(r,h)}); bump('case B holes')
def test_even_rows(k):
    n=2*k; BB=3*k*k-4*k+1; cnt=0
    C=lambda a:[2*j-1 for j in range(1,a+1)]+[2*j for j in range(a+1,k+1)]
    for gap in range(0,k):   # 0: start row 1 with no triple; also start row 2
        for start in((1,2) if gap==0 else (1,)):
            R=[start+2*i+(1 if gap and i>=gap else 0) for i in range(k)]
            if R[-1]>n: continue
            for A in itertools.product(range(k+1),repeat=k):
                if k==5 and random.random()>.12: continue
                Q=frozenset((r,c) for r,a in zip(R,A) for c in C(a))
                P=set()
                for r,a in zip(R,A): P|={(r,x+1) for x,y in hgaps(C(a))}
                if gap:
                    lo,hi=gap-1,gap; pr=[]
                    for c1 in C(A[lo]):
                        for c2 in C(A[hi]):
                            if abs(c1-c2) in(0,3): s=(c2>c1)-(c2<c1); pr.append((R[lo]+1,c1+s))
                    assert len(pr)<=2*k-1; P|=set(pr)
                else: lo=hi=0
                order=[(i,i-1) for i in range(hi+1,k)]+[(i,i+1) for i in range(lo-1,-1,-1)]
                for i,j in order:
                    a=A[i]; mid=(R[i]+R[j])//2
                    if a==0: h=1
                    elif a==k: h=n
                    elif (R[j],2*a+1) in P: h=2*a
                    else: assert (R[j],2*a) in P; h=2*a+1
                    P|={(mid,x) for x in range(1,n+1) if x!=h}
                assert not P&Q and len(P)<=BB and not attacks(n,Q,P),(R,A); cnt+=1
    print('even k-row construction k=%d: %d placements ok'%(k,cnt))
def sweep(n,Q):
    P=set()
    rows={r:sorted(x for y,x in Q if y==r) for r in range(1,n+1)}
    for r in range(1,n+1):
        F=set()
        if 1<r<n: F={x+i for x in rows[r-1] for i in(-1,0,1) if 1<=x+i<=n}
        for a,b in hgaps(rows[r]):
            if not any(a<x<b for x in F): F.add(a+1)
        # squares may coincide for mixed gaps
        P|={(r,x) for x in F}
    assert not P&Q
    return P
def test_sweep(n,ms,frac=1):
    c=0
    for m in ms:
        for Q,p in place(n,m):
            if random.random()>frac: continue
            P=sweep(n,Q); U=frozenset((n+1-y,x) for y,x in Q); P2=sweep(n,U)
            assert not attacks(n,Q,P) and not attacks(n,U,P2)
            em=2*(n*n-m)-len(P)-len(P2); assert em>=(n+1)**2-4*m,(Q,em)
            assert p<=n*n-m--(-((n+1)**2-4*m)//2) and p<=min(len(P),len(P2)); c+=1
    print('sweep bound n=%d: %d placements ok'%(n,c))
if __name__=='__main__':
    random.seed(1)
    for n in(5,7,9):
        k=(n+1)//2
        for d in(1,2): stats.clear(); test_odd(n,k*k-d); print(n,d,{a:b for a,b in stats.items() if a!='ex'}); print('   ',stats.get('ex'))
    test_odd(3,3)
    for k in(3,4,5): test_even_rows(k)
    test_sweep(3,range(1,5)); test_sweep(4,range(1,5)); test_sweep(5,range(1,10)); test_sweep(6,range(1,10),.02)
