"""Check the graph list, the labelled counts and the formulas.
Standard library only. Run via verify.sh for a fresh labelled count.
With a folder of House of Graphs files as third argument, compare with them too.
"""
from collections import Counter
from fractions import Fraction
from math import factorial
from pathlib import Path
import sys,json

ORDERS=(34,36,38,40)
CATALOG={34:1,36:3,38:13,40:153}
# columns of the two tables in the paper and auxiliary symmetry data
# total, bipartite, labelled, best, next, representative, automorphisms, cycles
TABLE={
 34:(1,1,1671168,19710,None,1,24,78),
 36:(3,3,247726080,20700,20764,2,36,72),
 38:(13,10,147479592960,21690,21722,12,24,66),
 40:(155,101,707386775961600,22600,22616,140,20,55),
}
FACTORS={
 34:[[1,0]]+[[1,-4]]*2+[[1,-5,1]]*2+[[1,-8,16,-1]]*2+[[1,-8,16,-4]],
 36:[[1,0]]*2+[[1,-1]]+[[1,-4]]*2+[[1,-18,123,-388,531,-207,9]]*2,
 38:[[1,0]]*2+[[1,-2],[1,-3]]+[[1,-5]]*4+[[1,-4,1]]*2+[[1,-5,2]]*3,
 40:[[1,-1]]+[[1,-5]]*2+[[1,-10,28,-15,1]]*2+[[1,-10,30,-25,5]]*2,
}

def require(ok,msg):
    if not ok:raise ValueError(msg)

def graph(n,edges):
    require(n in ORDERS,'order')
    g=[set() for i in range(n)]
    for u,v in edges:
        require(0<=u<v<n and v not in g[u],'invalid edge')
        g[u].add(v)
        g[v].add(u)
    require(all(len(x)==3 for x in g),'degrees')
    return g

def decode(line):
    n,*data=map(int,line.split())
    require(len(data)==3*n,'edge list length')
    return graph(n,zip(data[::2],data[1::2]))

def g6(line,n):
    require(ord(line[0])-63==n and all(63<=ord(c)<=126 for c in line),'g6')
    bits=''.join(f'{ord(c)-63:06b}' for c in line[1:])
    length=n*(n-1)//2
    require(bits[length:]=='0'*(-length%6),'g6 padding')
    return graph(n,((u,v) for v in range(n) for u in range(v)
                    if bits[v*(v-1)//2+u]=='1'))

def distances(g):
    table=[]
    for root in range(len(g)):
        d=[-1]*len(g)
        parent=[None]*len(g)
        d[root]=0
        q=[root]
        for i in q:
            for j in g[i]:
                if d[j]==-1:
                    d[j]=d[i]+1
                    parent[j]=i
                    q.append(j)
                elif parent[i]!=j and parent[j]!=i:
                    require(d[i]+d[j]+1>=8,'short cycle')
        require(len(q)==len(g),'disconnected')
        table.append(d)
    return table

def iso_count(D,E,one=False):
    # Every distance-preserving bijection once, by individualizing a vertex
    # with fewest available images and intersecting distance spheres.
    n=len(E)
    spheres=[]
    for row in E:
        s=[0]*n
        for i,x in enumerate(row):s[x]|=1<<i
        spheres.append(s)
    def rec(dom):
        if not dom:return 1
        i=min(dom,key=lambda u:dom[u].bit_count())
        candidates=dom.pop(i)
        count=0
        while candidates:
            j=candidates.bit_length()-1
            candidates-=1<<j
            nd={}
            for u,mask in dom.items():
                m=mask&spheres[j][D[i][u]]
                if not m:break
                nd[u]=m
            else:
                count+=rec(nd)
                if one and count:return 1
        return count
    return rec({u:(1<<n)-1 for u in range(n)})

def incidence(g,D):
    # number of 8-cycles on each directed edge via links between leaves
    def leaves(i,j):
        return [k for k in range(len(g)) if D[i][k]==3 and D[j][k]==4]
    c=Counter()
    for i,adj in enumerate(g):
        for j in adj:
            other=set(leaves(j,i))
            c[sum(len(g[k]&other) for k in leaves(i,j))]+=1
    return c

def profile(g):
    # diagonal entries through length 11, including odd walks
    n=len(g)
    rows=[]
    for i in range(n):
        x=[int(i==j) for j in range(n)]
        diag=[]
        for _ in range(11):
            x=[sum(x[k] for k in nb) for nb in g]
            diag.append(x[i])
        rows.append(tuple(diag))
    return tuple(sorted(rows))

def determinant(g,x):
    # Bareiss elimination. Called for x larger than the degree.
    a=[[x if i==j else -int(j in nb) for j in range(len(g))]
       for i,nb in enumerate(g)]
    last=1
    for k,r in enumerate(a):
        pivot=r[k]
        require(pivot>0,'unexpected pivot')
        for s in a[k+1:]:
            for j in range(k+1,len(a)):
                val=s[j]*pivot-r[j]*s[k]
                s[j],rem=divmod(val,last)
                require(rem==0,'division')
        last=pivot
    return last

def evaluate(desc,x):
    z=0
    for u in desc:z=z*x+u
    return z

def formulas(g,D,d):
    v=len(g)
    q=d['Q']
    require(len(q)==v//2 and q[0]==1,'degree Q')
    require(sum(len(f)-1 for f in FACTORS[v])==v//2-1,'factor degree')
    # Check Q and the displayed factors by exact interpolation.
    for x in range(4,5+v//2):
        y=x*x
        z=1
        for f in FACTORS[v]:z*=evaluate(f,y)
        require(z==evaluate(q,y) and (y-9)*z==determinant(g,x),'Q or factors')
    tr=[0]*(v//2)
    for i in range(v):
        a=[int(j==i) for j in range(v)]
        for k in range(v//2):
            a=[sum(a[h] for h in nb) for nb in g]
            tr[k]+=sum(u*u for u in a)
    require(tr==d['even'],'even traces')
    dense=[{j for j,x in enumerate(row) if x%2 and j not in g[i]} for i,row in enumerate(D)]
    for branch,p in [('first',v//2)]+([('second',v//4)] if v%4==0 else []):
        a=p-3
        n=4*p-1
        coeff=d[branch]
        require(len(coeff)==n+1 and coeff[n]!=0,'P degree')
        require((branch=='first' and p>=16 and n-10==4*a+1)
                or (branch=='second' and p<2*a<2*p and n-11==4*a),'branch')
        for t in range(2,n+5):
            y=evaluate(reversed(coeff),t)
            val=determinant(dense,p*t+a)
            z=evaluate(q,(p*t+a)**2)
            if branch=='first':
                require(t*t*y==4*(t+1)*val**2,'equation 3')
                require(y==4*p*p*(t+1)*((p*t+2*a)*z)**2,'first formula')
            else:
                require((t-1)*(p*(t+1)+2*a)*y==4*(p*t+2*a)*val,'equation 8')
                require(y==4*p*(p*t+2*a)*z,'second formula')

def verify(cert,mass,catalog=None):
    totals=[list(map(int,s.split())) for s in Path(mass).read_text().splitlines()]
    require([row[0] for row in totals]==list(ORDERS),'count orders')
    results=json.loads((cert/'results.json').read_text())
    def integral(x):
        if isinstance(x,dict):return all(map(integral,x.values()))
        if isinstance(x,list):return all(map(integral,x))
        return type(x) is int
    require(integral(results),'noninteger certificate')
    require(set(results)==set(map(str,ORDERS)),'results keys')
    graphs={n:[] for n in ORDERS}
    for line in (cert/'graphs').read_text().splitlines():
        g=decode(line)
        graphs[len(g)].append(g)
    for n,*counts in totals:
        d=results[str(n)]
        require(set(d)=={'Q','even','histogram','graph','first'}|
                ({'second'} if n%4==0 else set()),'fields')
        seen={}
        actual=[Fraction(0)]*17
        ranking=[]
        groups=[]
        for idx,g in enumerate(graphs[n],1):
            D=distances(g)
            key=profile(g)
            require(key not in seen,'duplicate profile')
            seen[key]=(idx,D)
            aut=iso_count(D,D)
            require(aut>0,'identity')
            groups.append(aut)
            for e,num in incidence(g,D).items():
                actual[e]+=Fraction(num*16384*factorial(n-30),aut)
            if all(D[0][i]%2!=D[0][j]%2 for i in range(n) for j in g[i]):
                ranking.append((sum(x[7] for x in key),idx))
        require(actual==counts,'labelled mass mismatch')
        ranking.sort()
        best,index=ranking[0]
        hist=Counter(x for x,_ in ranking)
        require(hist[best]==1 and index==d['graph'],'winner')
        require([list(pair) for pair in sorted(hist.items())]==d['histogram'],'histogram')
        winner=graphs[n][index-1]
        D=distances(winner)
        cycles=sum(e*k for e,k in incidence(winner,D).items())//16
        require(best==543*n+16*cycles,'eighth trace baseline')
        row=(len(graphs[n]),len(ranking),sum(counts),best,
             ranking[1][0] if len(ranking)>1 else None,index,groups[index-1],cycles)
        require(TABLE[n]==row,'displayed table')
        formulas(winner,D,d)
        if catalog:
            for j,line in enumerate((Path(catalog)/f'Generated_graphs.{n}.08.g6').read_text().splitlines(),1):
                h=g6(line,n)
                key=profile(h)
                require(key in seen,'unmatched catalog row')
                i,D=seen.pop(key)
                require(iso_count(D,distances(h),True),'catalog isomorphism')
                require((i==index)==(j==CATALOG[n]),'catalog index')
            require(not seen,'incomplete catalog file')
        print(n,*row,flush=True)

if __name__=='__main__':
    verify(Path(sys.argv[1]),sys.argv[2],sys.argv[3] if len(sys.argv)>3 else None)
    print('PASS')
