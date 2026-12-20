"""Discovery by gluing six-cycles one edge at a time."""
from itertools import product
from functools import cache

# Each cell is drawn A----B on the left common edge, then four fresh vertices.
# In cyclic order A 0 1 2 3 B, the next common edge starts at d=0,1 or 2.
def edge(a,b):
    return (a,b) if a<b else (b,a)

def cells(word):
    a,b = 0,1
    for j,d in enumerate((1,*word,None)):
        c = [a,*range(2+4*j,6+4*j),b]
        nxt = () if d==None else tuple(c[1+d:3+d])
        yield c,nxt
        if nxt: a,b = nxt

@cache
def local(first,last,d,ind,st):
    # 1 chosen, 0 covered, -1 needs to be covered
    n = 6 if first else 4
    result = []
    for new in product([0,1],repeat=n):
        x = new if first else (max(0,st[0]),*new,max(0,st[1]))
        if ind and any(x[i] and x[i-1] for i in range(6)): continue
        rem = {i for i in range(6) if not (x[i-1] or x[i] or x[(i+1)%6])}
        if not first:
            rem -= {j for j,s in zip([0,5],st) if s==0}
        nb = [] if last else [1+d,2+d]
        if rem.issubset(nb):
            result.append((tuple(-1 if i in rem else x[i] for i in nb),new))
    return result

def solve(word,ind):
    dp = {(): (0,())}
    for j,(c,nxt) in enumerate(cells(word)):
        dp2={}
        for st,(v,w) in dp.items():
            for t,new in local(j==0,not nxt,c.index(nxt[0])-1 if nxt else None,ind,st):
                choice = tuple(i for i,b in zip(c if j==0 else c[1:-1],new) if b)
                dp2[t]=min(dp2.get(t,(999,())),(v+len(choice),w+choice))
        dp=dp2
    return dp[()]

def values(word):
    return tuple(solve(word,i)[0] for i in (False,True))

if __name__=='__main__':
    for k in range(9):
        for tail in [ (0,2),(2,0) ]:
            word=(0,2)+(1,)*k+tail
            print(word,values(word))
    for word in product(range(3),repeat=7):
        if word>word[::-1] or word>tuple(2-i for i in word): continue
        g,i=values(word)
        if g<i and all(a==b for a,b in map(values,[word[1:],word[:-1]])):
            print('candidate (geometry unchecked)',word,g,i)
