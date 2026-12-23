# Written by the second AI referee, in a separate session on another machine, after reading our programs. Published unchanged apart from this header.
# Usage: ref_complete.py (do not use python -O)
# Referee's test of the completion in 2g-2 calls (proof of Theorem 3), all n,k with g>=r+2 in range; blanks random or packed in one row / one column / off the diagonal.
import random,sys
R=random.Random(3);BAD=len(sys.argv)>1;cnt=need=fail=0
def done(n,C):
    K=[1<<i for i in range(n)]
    for c in C:
        assert len(set(c))==len(c)==k
        u=0
        for p in c:u|=K[p]
        for p in c:K[p]=u
    return all(x==(1<<n)-1 for x in K)
def base(n,k,G,mode):
    global need
    N=[[1]*G for _ in range(G)]
    for _ in range(k-G):               # add a random permutation matrix
        p=list(range(G));R.shuffle(p)
        for i in range(G):N[i][p[i]]+=1
    cells=[(i,j) for i in range(G) for j in range(G) for _ in range(N[i][j])];nb=G*k-n;assert 0<=nb<=k-2
    R.shuffle(cells)
    if mode==1:cells.sort(key=lambda c:c[0])
    if mode==2:cells.sort(key=lambda c:c[1])
    if mode==3:cells.sort(key=lambda c:N[c[0]][c[1]])
    ppl=cells[nb:];row=[[p for p,c in enumerate(ppl) if c[0]==i] for i in range(G)];S=[]
    fill=lambda c:c+R.sample([p for p in range(n) if p not in c],k-len(c))
    for j in range(G):
        c=[p for p,x in enumerate(ppl) if x[1]==j];have={ppl[p][0] for p in c}
        for i in range(G):
            if i not in have:
                need+=1
                if not BAD:
                    x=R.choice(row[i]);assert x not in c;c.append(x)
        assert len(c)<=k;S.append(fill(c))
    return [fill(r) for r in row]+S
for k in range(2,10):
    q=k-1
    for r in range(1,q+1):
        for g in range(r+2,k+6):
            n=1+(g-1)*q+r;G=min(g-1,k);n0=1+G*q+r
            for mode in range(4):
                for rep in range(3):
                    C=base(n0,k,G,mode);x=n0
                    while x<n:new=list(range(x,x+q))+[0];C=[new]+C+[new];x+=q
                    assert len(C)==2*g-2;ok=done(n,C);cnt+=1;fail+=not ok;assert ok or BAD
print('completions',cnt,'cells without a person',need,'incomplete',fail)
