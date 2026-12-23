# Written by the second AI referee, in a separate session on another machine, before that session opened our programs. Published unchanged apart from this header.
# Usage: ref_descent.py (do not use python -O)
# Referee's test of the descent in Case I: random in-tree U (k children per call), out-tree W, every U call sends exactly q arrows to W,
# every W call but s receives exactly q. Then run the descent of the text; the pair it returns must not be joined by any path (checked by plain search).
import random,sys
PL=sys.argv[1] if len(sys.argv)>1 else ''
R=random.Random(5);done=0;steps=0;skip=0
def tree(N,k):               # parent array; node i>0 has parent <i; at most k children
    ch=[[] for _ in range(N)];par=[None]*N;mode=R.random()
    for i in range(1,N):
        c=[j for j in range(i) if len(ch[j])<k]
        j=c[-1] if mode<.3 else R.choice(c);par[i]=j;ch[j].append(i)
    return par,ch
for trial in range(40000):
    q=R.randint(1,5);k=q+1;nu=R.randint(1,9);nw=nu+1    # |U|=g-2,|W|=g-1
    pu,cu=tree(nu,k);pw,cw=tree(nw,k)
    # cross arrows: each U call sends q (t: q), each W call but s receives q: total q*nu = q*(nw-1)
    slots=[b for b in range(1,nw) for _ in range(q)]
    if R.random()<.5:R.shuffle(slots)
    arr={a:slots[a*q:(a+1)*q] for a in range(nu)}
    if R.random()<.5:                       # adversarial: a sends to many different subtrees
        slots.sort(key=lambda b:(R.random()));arr={a:slots[a::nu] for a in range(nu)}
    lu=lambda a:[a]+(lu(pu[a]) if pu[a] is not None else [])
    lw=lambda b:[b]+(lw(pw[b]) if pw[b] is not None else [])
    def sub(ch,a):
        o=[a]
        for x in o:o+=ch[x]
        return set(o)
    def joined(a,b):L=set(lw(b));return any(x in L for y in lu(a) for x in arr[y])
    a=b=0;res=None
    while res is None:
        Ua=sub(cu,a);Wb=sub(cw,b);la=set(lu(a));lb=set(lw(b))
        assert not any(x in lb for y in Ua|la for x in arr[y]);assert not any(x in Wb for y in la-{a} for x in arr[y])
        good=[c for c in cw[b] if not any(x in sub(cw,c) for x in arr[a])]
        if PL=='child':good=cw[b][:]
        nend=k-len(cw[b])
        if nend>0 and (not good or R.random()<.3):      # b' an ender at b, starter anywhere in U_a that has starters
            c=[y for y in Ua if len(cu[y])<k];res=(R.choice(c),b);break
        assert good;b2=R.choice(good)
        g2=[c for c in cu[a] if not any(b2 in arr[y] for y in sub(cu,c))]
        nst=k-len(cu[a])
        if nst>0 and (not g2 or R.random()<.3):
            c=[y for y in sub(cw,b2) if len(cw[y])<k];res=(a,R.choice(c));break
        assert g2;a=R.choice(g2);b=b2;steps+=1
    assert not joined(*res);done+=1
print('descents ok',done,'inner steps',steps)
