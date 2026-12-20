"""Generate the lower witnesses and explicit unnormalised product sums."""
import json
from collections import deque
from itertools import combinations, product
from explore import checks, conflict, data
def witness(n,E):
    tab=checks(n,E)
    def choice(v,a):
        L=[w for w in tab if w[v]==a]
        for x,y in combinations(L,2):
            if conflict(x,y):return [[w,tab[w]] for w in [x,y]]
        return [[w,tab[w]] for w in L[:1]]
    rows=[{a:choice(i,a) for a in 'XYZ'} for i in range(n)]
    q=3*(1<<(n//2-1))
    def bound(row):
        num=0
        den=1
        for L in row.values():
            if L:
                num+=2*(q+len(L)-1)
                den+=2
        return (num+den-1)//den
    v=max(range(n),key=lambda i:(bound(rows[i]),sum(map(len,rows[i].values()))))
    return dict(v=v,groups=rows[v],lower=bound(rows[v]))
def masks(n):
    return [(sum(1<<i for i in S),S) for S in combinations(range(n),n//2+1)]
def adj(n,E):
    G=[0]*n
    for i,j in E:
        G[i]|=1<<j
        G[j]|=1<<i
    return tuple(G)
def find(n,edges,budget):
    """Try deleting an edge so a cover and a smaller residual cover work."""
    sets=masks(n)
    G=adj(n,edges)
    queue=deque([(G,[])])
    seen={G}
    for _ in range(budget):
        if not queue:break
        G,path=queue.popleft()
        for M,S in sets:
            hits=[]
            for i in S:
                if M&G[i]:
                    hits.append(i)
                    if len(hits)>2:break
            if len(hits)!=2: continue
            a,b=hits
            for N,T in sets:
                # independent set of size m on n-2 vertices
                if (N>>a&1)+(N>>b&1)!=1:continue
                U=N&~(1<<a|1<<b)
                if all(not (G[j]&U) for j in T if j not in (a,b)):
                    return path,G,a,b,[j for j in range(n) if j not in S],[j for j in range(n) if j not in T and j not in (a,b)]
        for v,L in enumerate(G):
            if L.bit_count()<2:continue
            H=tuple(x^(L^(1<<i)) if L>>i&1 else x for i,x in enumerate(G))
            if H not in seen:
                queue.append((H,path+[(v,L)]))
                seen.add(H)
def expand(n,edges,budget=500):
    found=find(n,edges,budget)
    if found is None:return
    path,G,a,b,C,D=found
    F=[(i,j) for i,j in combinations(range(n),2) if G[i]>>j&1 and (i,j)!=(a,b)]
    def pair(x):return [int(x.real),int(x.imag)]
    out=[]
    for C0,base,factor in [(C,{},1),(D,{a:1,b:1},-2)]:
        for bits in product([0,1],repeat=len(C0)):
            fixed={**base,**dict(zip(C0,bits))}
            phase=factor
            line=[[1,1] if j not in fixed else [1-fixed[j],fixed[j]] for j in range(n)]
            for i,j in F:
                if i not in fixed:i,j=j,i
                if fixed[i]:
                    if j in fixed:phase*=(-1)**fixed[j]
                    else:line[j][1]*=-1
            for v,L in reversed(path):
                x,y=line[v]
                line[v]=[x+1j*y,y+1j*x]
                for j in range(n):
                    if L>>j&1:line[j][1]*=1j
            line[0]=[phase*x for x in line[0]]
            out.append([[pair(x),pair(y)] for x,y in line])
    return out
def cycle(n):return [(i,i+1) for i in range(n-1)]+[(0,n-1)]
def ring7():
    tab=checks(7,cycle(7))
    byset={S:w for S in combinations(range(7),4) if 0 in S for w in tab if all(c=="I" or j in S for j,c in enumerate(w))}
    return [[list(S),w,byset[tuple(i for i in range(7) if not i or i not in S)]] for S,w in sorted(byset.items()) if S in [(0,1,3,6),(0,1,4,6),(0,1,3,5),(0,1,3,4),(0,3,4,6)]]
if __name__=='__main__':
    from collections import Counter
    lower={}
    sums={}
    leaves={}
    for id,n,E in [(8,5,cycle(5)),*data()]:
        lower[id]=witness(n,E)
        if id in (39,41,45):
            j=next(b for a,b in E if a==0)
            V=[a for a in range(7) if a not in (0,j)]
            F=[(V.index(a),V.index(b)) for a,b in E if a in V and b in V]
            leaves[id]=[j,sorted(checks(5,F))]
        terms=expand(n,E)
        if terms:sums[id]=terms
    print(Counter((v['lower'],len(sums.get(i,[]))) for i,v in lower.items()))
    print("Counts above use only the basic inequality. Run verify.py for the full results.")
    for path,tab in [('leaves',leaves),('cuts',lower),('products',sums),('heptagon',ring7())]:
        with open(path+'.json','w') as f:
            f.write('{\n'+',\n'.join(json.dumps(str(i))+':'+json.dumps(x,separators=(',',':')) for i,x in tab.items())+'\n}\n' if isinstance(tab,dict) else json.dumps(tab,indent=1)+'\n')
