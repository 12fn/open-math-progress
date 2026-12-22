"""Referee's own test of Theorem 2, the supplementary rows and the matching upper bound.
Own construction from the text; games compared with subset-sum bitsets over real voter multisets."""
import itertools, math
from fractions import Fraction as Fr

def fib(n):
    a,b=0,1
    for _ in range(n): a,b=b,a+b
    return a
def blocks(ks,ws,cap):
    b=1; mask=(1<<cap)-1
    for k,w in zip(ks,ws):
        for _ in range(min(k,cap//w+1)): b|=(b<<w)&mask
    return b
def rnd(t):
    f=[math.floor(x) for x in t]; d=sum(t)-sum(f); assert d.denominator==1
    for i in range(len(t)):
        if d and t[i]!=f[i]: f[i]+=1; d-=1
    assert d==0; return f
def nxt(bits,t):
    """least attainable block sum >= t"""
    t=max(t,0); x=bits>>t
    return None if not x else t+((x&-x).bit_length()-1)
def sig(bits,Q,u):
    return tuple(nxt(bits,Q-sum(x for x,e in zip(u,S) if e)) for S in itertools.product((0,1),repeat=len(u)))
def ntypes(ks,ws,u,Q):
    v=[(x,1) for x in u]+list(zip(ws,ks)); n=len(v); cl=[]
    def same(i,j):
        k=[c-(h in(i,j)) for h,(w,c) in enumerate(v)]; b=blocks(k,[w for w,_ in v],Q+1)
        lo,hi=sorted((v[i][0],v[j][0])); return not (b>>max(0,Q-hi))&((1<<(Q-max(0,Q-hi)-lo))-1)
    for i in range(n):
        for c in cl:
            if same(c,i): break
        else: cl.append(i)
    return len(cl)
def member(m,r):
    c,a,b=fib(2*r),fib(2*r+1),fib(2*r+2); Q=a*b*c; A,B,D=b*c,a*c,a*b
    assert D-A-B==1 and all(math.gcd(x,y)==1 for x,y in((a,b),(b,c),(a,c)))
    p=[Fr(2*i,m*(m+1)) for i in range(1,m+1)]
    x=rnd([Fr(a,m)]*m); y=rnd([Fr(b*(m-1),m)]*m); z=rnd([c*q for q in p])
    s=[xi*A+yi*B+zi*D-Q for xi,yi,zi in zip(x,y,z)]
    rho=min(Fr(1,m),p[0]); H=math.floor(rho*c/2); K=H//(m-1)
    cond=rho*c>2*m and min(s)>D and all(t-q>D for q,t in zip(s,s[1:]))
    return (a,b,c),Q,(A,B,D),s,H,K,cond
def test(m,r,Ps,types=True,limit=3000):
    (a,b,c),Q,W,s,H,K,cond=member(m,r); assert sum(s)==Q
    for P in Ps:
        ks=(a+P,b,c); bits=blocks(ks,W,Q+1); base=sig(bits,Q,s); cnt=0
        import random; rg=random.Random(1)
        full=(K+1)**(m-1)
        it=itertools.product(range(K+1),repeat=m-1) if full<=limit else [tuple(rg.randint(0,K) for _ in range(m-1)) for _ in range(limit)]+[(K,)*(m-1)]
        for d in it:
            u=[x+e for x,e in zip(s,(*d,-sum(d)))]; assert min(u)>0 and sum(u)==Q
            assert sig(bits,Q,u)==base,(m,r,P,d); cnt+=1
        T=ntypes(ks,W,s,Q) if types else '-'
        assert T in('-',m+3)
        # dual: q-Q = Q*(loser slack)+..., total=(4+P/a)q at least
        assert W[0]+W[1]+(c-1)*W[2]==Q-1
        print(f't={m+3} n={m+a+b+c+P} blocks={a,b,c} P={P} Q={Q} K={K} choices={full} tested={cnt} types={T} proof-size-conditions={cond}',flush=True)
def exact(ks,s):
    """all optimal individual vectors: q,blocks,sum forced; intervals per subset are necessary+sufficient"""
    Q=math.prod(ks); W=[Q//k for k in ks]; bits=blocks(ks,W,Q+1); m=len(s)
    att=[t for t in range(Q+1) if bits>>t&1]
    import bisect
    def rng(v):  # threshold Q-v lies in (prev,next]
        i=bisect.bisect_left(att,Q-v); hi=att[i]; lo=att[i-1] if i else -10**9
        return Q-hi,Q-lo-1
    R={S:rng(sum(s[i] for i in S)) for k in range(1,m+1) for S in itertools.combinations(range(m),k)}
    out=[]
    def rec(u):
        k=len(u)
        if k==m:
            if sum(u)==Q: out.append(tuple(u))
            return
        L,U=R[(k,)]
        if k==m-1: L=max(L,Q-sum(u)); U=min(U,Q-sum(u))
        for x in range(max(L,0),U+1):
            w=u+[x]
            if all(R[S+(k,)][0]<=sum(w[i] for i in S+(k,))<=R[S+(k,)][1] for j in range(1,k+1) for S in itertools.combinations(range(k),j)): rec(w)
    rec([]); return out,W,Q
if __name__=='__main__':
    for ks,s,K in (((13,21,8),[787,1397],4),((34,55,21),[5568,6724,11619,15359],2)):
        o,W,Q=exact(ks,s); m=len(s)
        claimed={tuple(x+e for x,e in zip(s,(*d,-sum(d)))) for d in itertools.product(range(K+1),repeat=m-1)}
        print('supplementary',ks,'Q',Q,'n',sum(ks)+m,'types',ntypes(ks,W,s,Q),'claimed',len(claimed),'all present',claimed<=set(o),
              'EXACT number of optima',len(o),'bound (c+1)^(m-1)=',(min(ks)+1)**(m-1))
        if m==2: print('   ',sorted(o))
    o,W,Q=exact((4,17,19),[93,161,313,320,405]); print('45-voter exact by same routine',len(o),W,Q)
    for r in (3,4,5): test(2,r,(0,1,7,50))
    # every n in the padding window from r=4 to r=5 for t=5
    ka=sum(member(2,4)[0]); kb=sum(member(2,5)[0]); test(2,4,range(kb-ka),types=False) if kb-ka<200 else None
    for r in (4,5): test(3,r,(0,3,100))
    test(4,5,(0,5)); test(5,6,(0,),types=False,limit=150)
