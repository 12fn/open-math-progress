"""Full six-label row DP on widths 2 and 3. No strip rules built in.
Use the computed maxima and the union of types at equality to certify
the unrestricted scope of the wider row checks in review.py."""
from itertools import product
from functools import cache
from review import formula,rows
def narrow(n,H):
    full=(1<<n)-1
    def left(x):return x>>1
    def right(x):return (x<<1)&full
    def side(x):return left(x)|right(x)
    choices=[]
    for labels in product('.wbBRQK',repeat=n):
        def mask(types):return sum(1<<i for i,ch in enumerate(labels) if ch in types)
        occ=mask('wbBRQK')
        line=mask('RQ')
        diag=mask('BQ')
        king=mask('K')
        if line and occ.bit_count()>1:continue
        if side(king)&occ:continue
        up=side(mask('wK'))|king
        down=side(mask('bK'))|king
        choices.append((occ,line,diag,up,down,int(bool(line|king)),int(not (line|diag|king))))
    def transitions(state):
        prev,seen,L,R,banned,vert,DL,DR=state
        forb=banned|vert|DL|DR
        for occ,line,diag,up,down,bad,pure in choices:
            if occ&forb or seen&line or diag&(L|R) or up&prev:continue
            dest=(occ,seen|occ,left(L|occ),right(R|occ),down,vert|line,left(DL|diag),right(DR|diag))
            yield dest,occ.bit_count(),bad,pure
    # Cache tuples, not spent iterators
    nextrows=cache(lambda state:tuple(transitions(state)))
    dp={(0,)*8:(0,1,1,0)}
    cap={}
    for m in range(1,H+1):
        new={}
        for state,(value,ways,pawns,flag) in dp.items():
            for dest,inc,bad,pure in nextrows(state):
                v=value+inc
                old,w,p,f=new.get(dest,(-1,0,0,0))
                if v>old:new[dest]=(v,ways,pawns*pure,flag|bad)
                if v==old:new[dest]=(v,ways+w,pawns*pure+p,f|flag|bad)
        dp=new
        c=max(v for v,w,p,f in dp.values())
        a=sum(w for v,w,p,f in dp.values() if v==c)
        h=sum(p for v,w,p,f in dp.values() if v==c)
        assert not any(f for v,w,p,f in dp.values() if v==c)
        assert (c,a,a-h)==formula(m,n)
        cap[m]=c
    print(n,H,'full-label rows, states',nextrows.cache_info().currsize,flush=True)
    return cap
if __name__=='__main__':
    two=narrow(2,60)
    three=narrow(3,60)
    for n in range(1,17):
        heights=range(2 if n==1 else 1,1+(60 if n<=8 else 18))
        for m in heights:
            if n>=2:
                upper=(n//2)*two[m] if n%2==0 else ((n-3)//2)*two[m]+three[m]
                assert upper==formula(m,n)[0]
        rows(n,heights)
