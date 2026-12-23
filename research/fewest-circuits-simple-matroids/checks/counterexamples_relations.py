"""Program C. Second definition-level check of the counterexamples, separately written: a set of vectors is a simplex iff its
space of linear relations is one-dimensional and spanned by a relation with no zero coefficient. Exact integers (fraction-free
elimination), all subsets of every size. Graph and line coordinates differ from those of counterexamples_ranks.py."""
import sys
if not __debug__: sys.exit('refusing to run under -O')
def relations(vs):
    """basis of integer relations among the columns vs, by tracking row operations on [v | e_i]"""
    n=len(vs[0]); k=len(vs); rows=[list(v)+[1 if i==j else 0 for j in range(k)] for i,v in enumerate(vs)]
    for c in range(n):
        p=[r for r in rows if r[c]]
        if not p: continue
        p0=p[0]; new=[]
        for r in rows:
            if r is p0: continue
            new.append([p0[c]*x-r[c]*y for x,y in zip(r,p0)] if r[c] else r)
        rows=new
    return [r[n:] for r in rows]
def simplexes(vs):
    m=len(vs); tot=0; full=len(vs)-len(relations(vs))
    for mask in range(1,1<<m):
        if bin(mask).count('1')>full+1: continue      # at least two independent relations
        R=relations([vs[i] for i in range(m) if mask>>i&1])
        if len(R)==1 and all(R[0]): tot+=1
    return full,m,tot
def assemble(parts):
    N=sum(len(p[0]) for p in parts); out=[]; o=0
    for p in parts:
        for v in p: w=[0]*N; w[o:o+len(v)]=v; out.append(w)
        o+=len(p[0])
    return out
edges=[[ (i==a)-(i==b) for i in range(4)] for a in range(4) for b in range(a)]      # complete graph on 4 vertices, in the hyperplane sum = 0
pts=lambda k:[[1,(-1)**i*i*i+3] for i in range(k)]                                   # k points of a line
def plane(v): return [[1,3*i+1,0] for i in range(v-2)]+[[1,1,1],[2,2,-5]]             # both new points and [1,1,0] on one line
def rowmin(n,m):
    t=n//2; s=sorted(((m-2+i)//t for i in range(t))); return assemble([plane(s[0]+2)]+[pts(k) for k in s[1:]])
want={(3,6):(7,8),(5,10):(11,12),(5,11):(17,18),(7,14):(15,16),(7,15):(21,22),(7,16):(27,28)}
for ks in [[],[4],[5],[4,4],[4,5],[5,5]]:
    a=simplexes(assemble([edges]+[pts(k) for k in ks])); b=simplexes(rowmin(a[0],a[1]))
    assert a[:2]==b[:2]; assert (a[2],b[2])==want[a[:2]]; print(*a[:2],':',a[2],b[2],flush=True)
print('ALL CHECKS PASSED')
