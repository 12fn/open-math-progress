"""The construction of Proposition 11 in proof.md: 2g-2 calls inform everybody when g >= r+2 (a known result).
The blank places are put at random, or packed into one row or one column, or into cells with one token,
so that some cells contain no person. The repair of such cells is then needed. Refuses python -O.
The way of placing the blanks is taken from the second reader's program audit/ref_complete.py."""
import sys, random
if not __debug__: sys.exit("refusing to run without assertions")
R=random.Random(9); REPAIR=True; stat=dict(completions=0,cells_without_person=0,packed=0)
def informs(n,k,C):
    K=[1<<i for i in range(n)]
    for c in C:
        assert len(c)==len(set(c))==k
        u=0
        for p in c:u|=K[p]
        for p in c:K[p]=u
    return all(x==(1<<n)-1 for x in K)
def square(n,k,G,mode):
    N=[[1]*G for _ in range(G)]
    for _ in range(k-G):
        p=R.sample(range(G),G)
        for i in range(G): N[i][p[i]]+=1
    assert all(sum(x)==k for x in N) and all(sum(x)==k for x in zip(*N))
    cells=[(i,j) for i in range(G) for j in range(G) for _ in range(N[i][j])]; R.shuffle(cells)
    if mode==1: cells.sort(key=lambda c:c[0])
    if mode==2: cells.sort(key=lambda c:c[1])
    if mode==3: cells.sort(key=lambda c:N[c[0]][c[1]])
    blanks=G*k-n; assert 0<=blanks<=G-2<=k-2
    people=cells[blanks:]; row=[[p for p,c in enumerate(people) if c[0]==i] for i in range(G)]; assert all(row)
    fill=lambda c:c+R.sample([p for p in range(n) if p not in c],k-len(c)); second=[]
    for j in range(G):
        c=[p for p,x in enumerate(people) if x[1]==j]; have={people[p][0] for p in c}
        for i in range(G):
            if i not in have:
                stat['cells_without_person']+=1
                if REPAIR: c.append(R.choice(row[i]))
        second.append(fill(c))
    return [fill(x) for x in row]+second
for k in range(2,10):
    q=k-1
    for r in range(1,q+1):
        for g in range(r+2,k+6):
            n=1+(g-1)*q+r; G=min(g-1,k)
            for mode in range(4):
                for rep in range(3):
                    x=1+G*q+r; C=square(x,k,G,mode)
                    while x<n: new=[0]+list(range(x,x+q)); C=[new]+C+[new]; x+=q
                    assert len(C)==2*g-2 and informs(n,k,C),"completion: somebody misses something"
                    stat['completions']+=1; stat['packed']+=mode>0
assert stat['cells_without_person']>1000
print("completions",stat)
