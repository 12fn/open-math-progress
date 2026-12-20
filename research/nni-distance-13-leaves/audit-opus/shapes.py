# Independent: unrooted shape classes of the 66 sources; also checks each cert row's source matches sources.txt
import re, ast, sys
def parse(s): return ast.literal_eval(re.sub('[a-z]',lambda m:repr(m[0]),s))
def adj_of(t):
    adj={}; c=[0]
    def new(): c[0]+=1; return c[0]
    def add(a,b): adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    def rec(v):
        n=new()
        if isinstance(v,tuple): add(n,rec(v[0])); add(n,rec(v[1]))
        return n
    r=rec(t); z=new(); add(z,r); return adj
def code(adj,v,p):
    ch=sorted(code(adj,w,v) for w in adj[v] if w!=p); return '('+''.join(ch)+')'
def unrooted(adj): return min(code(adj,v,None) for v in adj)
src=[l.strip() for l in open('../sources.txt') if l.strip()]
codes=[unrooted(adj_of(parse(s))) for s in src]
print('sources',len(src),'distinct unrooted shapes',len(set(codes)))
# brute-force count of all unrooted shapes with 13 leaves by growing leaf insertion
def grow(n):
    shapes={'((()())())'} # placeholder start: 3-leaf star built properly below
    import itertools
    start={1:[2,3,4],2:[1],3:[1],4:[1]}
    cur={unrooted(start):start}
    for k in range(4,n+1):
        nxt={}
        for a in cur.values():
            edges=[(u,w) for u in a for w in a[u] if u<w]
            for (u,w) in edges:
                b={x:list(y) for x,y in a.items()}; m=max(b)+1; l=m+1
                b[u].remove(w); b[w].remove(u); b[m]=[u,w,l]; b[u].append(m); b[w].append(m); b[l]=[m]
                nxt.setdefault(unrooted(b),b)
        cur=nxt
    return cur
allsh=grow(13); print('all unrooted 13-leaf shapes',len(allsh), 'covered', set(codes)==set(allsh))
ok=all(open(f'../cert/{i}.txt').read().split()[0]==src[i-1] for i in range(1,67))
print('cert rows match sources.txt', ok)
mx=[int(open(f'../cert/{i}.txt').read().split()[2]) for i in range(1,67)]
print('max over rows',max(mx),'min',min(mx),'rows at 24',[i+1 for i,m in enumerate(mx) if m==24])
