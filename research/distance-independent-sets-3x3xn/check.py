"""Standalone proof checker. Python 3.9+, standard library only."""
import json
from pathlib import Path
from sys import argv

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def window(r):
    # B[t][A] = transverse mask hit by centers A, t slices away.
    cells = [(a,b) for a in (-1,0,1) for b in (-1,0,1)]
    def ball(i,t):
        a,b = cells[i]
        return sum(1<<j for j,(c,d) in enumerate(cells)
                   if t+abs(a-c)+abs(b-d)<=r)
    B = []
    for t in range(r+1):
        row = [0]
        for i in range(9):
            mask = ball(i,t)
            row += [x|mask for x in row]
        B.append(row)
    letters = [A for A in range(512)
               if all(not (B[0][A^(1<<j)] & (1<<j)) for j in range(9) if A>>j&1)]
    # Full slice records (chosen, still uncovered), newest first.
    start = ((0,0),)*r
    index = {start:0}
    todo = [start]
    T = []
    final = []
    for i,S in enumerate(todo):
        if not any(U for _,U in S):
            final.append(i)
        blocked = 0
        for t,(A,_) in enumerate(S,1):
            blocked |= B[t][A]
        targets = []
        for C in letters:
            if C & blocked or S[-1][1] & ~B[r][C]:
                continue
            nxt = ((C,511 & ~(blocked|B[0][C])),)+tuple(
                (A,U & ~B[t][C]) for t,(A,U) in enumerate(S[:-1],1))
            if nxt not in index:
                index[nxt] = len(todo)
                todo.append(nxt)
            targets.append(index[nxt])
        T.append(targets)
    return T,final

def count(T,final,N):
    a = [0] # convention in the paper
    v = [1]+[0]*(len(T)-1)
    for _ in range(N):
        w = [0]*len(T)
        for i,row in enumerate(T):
            for j in row:
                w[j]+=v[i]
        a.append(sum(w[i] for i in final))
        v = w
    return a

def coprime(f,g):
    # 65537 is checked below. Both leading coefficients must survive reduction.
    p = 65537
    require(all(p%i for i in range(2,257)) and f[-1]%p and g[-1]%p,'bad reduction')
    while g:
        f = [a%p for a in f]
        while len(f)>=len(g):
            c = f[-1]*pow(g[-1],-1,p)
            k = len(f)-len(g)
            for j,b in enumerate(g):
                f[k+j] = (f[k+j]-c*b)%p
            while f and not f[-1]:
                f.pop()
        f,g = g,f
    return len(f)==1

def rows(name):
    return [list(map(int,s.split())) for s in (Path('sources')/name).read_text().splitlines() if s.strip()]

def check(path):
    data = json.loads(Path(path).read_text())
    require(len(data)==6,'missing entry')
    table = rows('table15.txt')
    require(len(table)==12 and all(len(t)==4 and t[0]==n for n,t in enumerate(table,1)),'table shape')
    for r,h in enumerate(data,1):
        P,Q = h['P'],h['Q']
        require(all(type(x)==int for x in P+Q) and P[0]==0 and Q[0]==1,'normalization')
        require(coprime(P,Q),'reducible')
        d = max(len(P),len(Q))-1
        T,final = window(r)
        expected = [(41,41,380),(78,77,871),(42,41,598),(48,48,547),(38,32,396),(37,37,371)]
        require((len(P)-1,len(Q)-1,len(T))==expected[r-1],"degree or state count")
        N = len(T)+d
        a = count(T,final,max(200,N))
        for n in range(N+1):
            lhs = sum(q*a[n-i] for i,q in enumerate(Q) if i<=n)
            require(lhs==(P[n] if n<len(P) else 0), f'coefficient mismatch r={r} n={n}')
        if r<=3:
            require(all(a[t[0]]==t[r] for t in table),'Table 15')
            terms = rows(f'b{231885+r}.txt')
            require(terms==[[i,a[i]] for i in range(201 if r==1 else 101)],'OEIS')
        print(r,'deg P,Q',len(P)-1,len(Q)-1,'states',len(T),'through',N,flush=True)

if __name__=='__main__':
    check(argv[1] if len(argv)>1 else 'cert/small.json')
