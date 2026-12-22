# explicit colourings of PROOF.md on random targets, k<=10 (0-based inside, statement 1-based)
import random,itertools,collections
from truth import embeds,conn,star
random.seed(7)
def host(w): # word over C5 digits
    N=len(w); return N,{(i,j):(int(w[i])-int(w[j]))%5 in(0,1,4) for i in range(N) for j in range(i+1,N)}
def notri(N,h): return all(h[a,b] or h[a,c] or h[b,c] for a,b,c in itertools.combinations(range(N),3))
def classes(blocks,cyc): # blocks list of (name,size), cyc = red cycle order
    return "".join(str(cyc.index(n))*s for n,s in blocks)
def nb(E,v): return {a+b-v for a,b in E if v in(a,b)}
def icon(E,a,b):
    V=range(a,b+1); e=[(x-a,y-a) for x,y in E if a<=x and y<=b]; return conn(b-a+1,e)
def rev(k,E): return [(k+1-b,k+1-a) for a,b in E]
def unsplit(k,E): return all(any(a<v<b for a,b in E) for v in range(2,k))
def hosts(k,E):
    N1,Nk=nb(E,1),nb(E,k)
    if (1,k) in E:
        if star(k,frozenset((a-1,b-1) for a,b in E)): return
        if len(N1)>1 and len(Nk)>1:
            for i in Nk-{1}:
                for j in N1-{k}:
                    N=2*k-1;d=i-1;e=k+j-2;z=k-1
                    def red(x,y):
                        if x==z: return y!=e
                        if y==z: return x!=d
                        return (x<z)==(y<z) or (x,y)==(d,e)
                    yield "ends-nonleaf",N,{(x,y):red(x,y) for x in range(N) for y in range(x+1,N)}
        elif len(N1)==1:
            for t in range(2,k):
                if nb(E,t)!={k}: yield ("ends-leaf",)+host(classes([("A",1),("B",k-2),("C",t-1),("D",1),("C",k-1-t),("E",1)],"ABDEC"))
        return
    if not unsplit(k,E): return
    any_=False
    for r in N1:
        for s in Nk:
            if r<=s: any_=True; yield ("r<=s",)+host(classes([("A",r-1),("B",s-1),("Z",1),("C",k-r),("D",k-s)],"ADBZC"))
            elif s>2 and icon(E,2,s) and icon(E,2,r): yield ("two-int",)+host("0"+"4"*(r-2)+"1"*(s-1)+"3"+"2"*(k-s)+"4"*(k-r))
    if N1=={k-1} and Nk=={2} and k>=5:
        M=[(a,b) for a,b in E if 2<=a and b<=k-2]; c={2}
        for _ in range(k): c|={y for e in M for y in e if set(e)&c}
        t=max(c)
        if t>=4: p=t-1; yield ("extreme",)+host("0"+"1"*p+"4"*(k-3)+"33"+"2"*(k-1-p))
def rtree(vs):
    vs=list(vs);random.shuffle(vs);return {tuple(sorted((vs[i],vs[random.randrange(i)]))) for i in range(1,len(vs))}
def rgraph(k,mode):
    if mode==0: E=rtree(range(1,k+1))
    elif mode==1: E=rtree(range(1,k+1))|{(1,k)}
    elif mode==2: E=rtree(range(2,k+1))|{(1,k)}
    elif mode==3: E=rtree(range(2,k))|{(1,k-1),(2,k)}
    elif mode==4:
        s=random.randrange(2,k-1);r=random.randrange(s+1,k); E=rtree(range(2,s+1))|{(1,r),(s,k)}
        E|=set((random.randrange(2,v),v) for v in range(s+1,r+1)); E|=set(tuple(sorted((v,random.randrange(2,v)))) for v in range(r+1,k))
    if random.random()<.4:
        for _ in range(random.randrange(1,4)):
            a,b=sorted(random.sample(range(2,k),2)) if k>4 else (2,3); E.add((a,b))
    return sorted(E)
cnt=collections.Counter();fail=0
def test(k,E):
    global fail
    e0=[(a-1,b-1) for a,b in E]
    for name,N,h in hosts(k,E):
        cnt[name,k]+=1
        if N!=2*k-1 or not notri(N,h) or embeds(k,e0,N,h): fail+=1; print("FAIL",name,k,E)
if __name__=="__main__":
    # exhaustive k<=5
    for k in (3,4,5):
        P=list(itertools.combinations(range(1,k+1),2))
        for m in range(1<<len(P)):
            E=[P[i] for i in range(len(P)) if m>>i&1]
            if conn(k,[(a-1,b-1) for a,b in E]): test(k,E)
    for k in range(6,11):
        for q in range(260):
            E=rgraph(k,q%5); assert conn(k,[(a-1,b-1) for a,b in E]); test(k,E); test(k,rev(k,E))
    for w,E in [("011442234",[(1,4),(2,5),(2,3),(2,4)]),("011442234",[(1,4),(2,5),(2,3),(3,4)]),("01114422334",[(1,5),(2,6),(2,3),(4,5),(2,5)])]:
        N,h=host(w);k=max(b for a,b in E); print("base",w,E,N==2*k-1,notri(N,h),not embeds(k,[(a-1,b-1) for a,b in E],N,h))
    # nine-vertex example
    E=[(1,5),(2,5),(2,6),(3,5),(4,5),(4,7),(4,8),(4,9)]; e0=[(a-1,b-1) for a,b in E]
    for w in open("hosts_k9.txt"):
        N,h=host(w.strip())
        if not embeds(9,e0,N,h): print("example nine-vertex tree avoided by",w.strip(),notri(N,h),N); break
    else: print("example: no host in list")
    # extension to n=4,5
    print("fail",fail); 
    for x in sorted(cnt): print(x,cnt[x])
