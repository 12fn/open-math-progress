# Own construction for v=18t+7 (my own Skolem search) + independent verification of their generator.
import sys, itertools
sys.path.insert(0,'..')
def skolem(s,hooked):
    n=2*s+(1 if hooked else 0); pos=[0]*(n+1)
    if hooked: pos[2*s]=-1  # hole at 2s, last position 2s+1
    pairs={}
    def rec(i):
        if i==0: return True
        for a in range(1,n+1-i):
            b=a+i
            if pos[a]==0 and pos[b]==0:
                pos[a]=pos[b]=i; pairs[i]=(a,b)
                if rec(i-1): return True
                pos[a]=pos[b]=0
        return False
    assert rec(s); return [pairs[i] for i in range(1,s+1)]
def verify(v,k,starters,short=False):
    """starters: list of base triples, each developed v times; plus short orbit {0,q,2q} if short."""
    blocks=set()
    for st in starters:
        for g in range(v): blocks.add(frozenset((x+g)%v for x in st))
    if short:
        q=v//3; blocks|={frozenset((g,g+q,g+2*q)) for g in range(q)}
    assert all(len(b)==3 for b in blocks)
    cov={}
    for b in blocks:
        for p in itertools.combinations(sorted(b),2): cov[p]=cov.get(p,0)+1
    sts = len(cov)==v*(v-1)//2 and set(cov.values())=={1} and len(blocks)==v*(v-1)//6
    # brute force all windows
    good=True
    for s in range(v):
        W=set((s+i)%v for i in range(k))
        for b in blocks:
            if b<=W: good=False;break
        if not good:break
    # also: k+1 fails? (tightness of this particular ordering)
    return sts,good
for t in range(2,9):
    v=18*t+7; H=9*t+3; M=7*t+3
    st=[]
    for j in range(2*t+1):
        x=t+1+j; y=3*t+2+((j+t)%(2*t+1)); st.append((0,x,x+y))
    hooked = t%4 in (2,3)
    for i,(a,b) in enumerate(skolem(t,hooked),start=1):
        st.append((0,i,M+b))
    sts,good=verify(v,5*t+3,st)
    sts2,good2=verify(v,5*t+4,st)
    print(f't={t} v={v}: STS={sts} (5t+3)-good={good} [ (5t+4)-good={good2} ] U={(5*v+19)//18}')
