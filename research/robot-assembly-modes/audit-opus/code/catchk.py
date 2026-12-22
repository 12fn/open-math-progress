"""Every Laman graph with <=10 vertices: every split V=B+M, one B-neighbour per M vertex, B rigid(2b-3 edges).
Compare catalogue count with count(B)*product; distinct-pin (author theorem) and arbitrary-pin formula."""
import re,itertools,sys,os
CAT=os.environ.get('CAT','cat')  # unpacked Zenodo 1245517 text files
from collections import Counter,defaultdict
from multiprocessing import Pool
from functools import lru_cache
def load(N):
    a=[int(x) for x in re.findall(r'\d+',open(f'{CAT}/LamanGraphs{N}.txt').read())]
    b=[int(x) for x in re.findall(r'\d+',open(f'{CAT}/Realizations{N}.txt').read())]
    assert len(a)==len(b); return list(zip(a,b))
def adj(g,N):
    pr=list(itertools.combinations(range(N),2)); A=[0]*N
    for k,(i,j) in enumerate(reversed(pr)):
        if g>>k&1: A[i]|=1<<j;A[j]|=1<<i
    return A
def canon(A):
    N=len(A); d=[bin(a).count('1') for a in A]
    col=[(d[i],tuple(sorted(d[j] for j in range(N) if A[i]>>j&1))) for i in range(N)]
    cl=defaultdict(list)
    for i in range(N): cl[col[i]].append(i)
    ks=sorted(cl); best=None
    for ps in itertools.product(*[itertools.permutations(cl[k]) for k in ks]):
        p=[x for q in ps for x in q]
        c=0
        for a in range(N):
            for b in range(a+1,N): c=c*2+(A[p[a]]>>p[b]&1)
        if best is None or c>best: best=c
    return (N,tuple(ks),best)
TAB={(2,((1,(1,)),(1,(1,)))):1}
def build():
    T={}
    for N in range(3,8):
        for g,c in load(N): T[canon(adj(g,N))]=c
    return T
def cycform(pat):
    n=len(pat);m=sum(pat[i]==pat[(i+1)%n] for i in range(n)); S=[j for j in range(n) if pat[j-1]==pat[(j+1)%n]!=pat[j]]
    I=sum(1 for k in range(len(S)+1) for J in itertools.combinations(S,k) if not any((j+1)%n in J for j in J))
    return 2**(n+1)-2**(m+1)*I-(2 if m==0 else 0)
T=None
@lru_cache(None)
def basecount(key):
    return 1 if len(key)==2 else T[canon(list(key))]
def one(arg):
    g,cnt,N=arg; A=adj(g,N); out=Counter()
    for mask in range(1,1<<N):
        M=[i for i in range(N) if mask>>i&1]
        if len(M)<3 or N-len(M)<2: continue
        if any(bin(A[i]&~mask).count('1')!=1 for i in M): continue
        B=[i for i in range(N) if not mask>>i&1]
        eb=sum(bin(A[i]&~mask).count('1') for i in B)//2
        if eb!=2*len(B)-3: out['base not rigid']+=1; continue
        pos={x:k for k,x in enumerate(B)}
        AB=tuple(sum(1<<pos[j] for j in B if A[i]>>j&1) for i in B)
        c=basecount(AB)
        # prune trees
        rem=set(M);trees=0
        while True:
            l=[i for i in rem if sum(A[i]>>j&1 for j in rem)==1]
            if not l: break
            rem.discard(l[0]);trees+=1
        pred=c*2**trees; pins=[]; ks=[]
        while rem:
            s=min(rem);path=[s];prev=None;cur=s
            while True:
                nx=[j for j in rem if A[cur]>>j&1 and j!=prev]
                assert len([j for j in rem if A[cur]>>j&1])==2
                prev,cur=cur,nx[0]
                if cur==s: break
                path.append(cur)
            pat=[(A[i]&~mask) for i in path]; pred*=cycform(pat); ks.append(len(path)); rem-=set(path)
        allp=[A[i]&~mask for i in M]; dist=len(set(allp))==len(allp)
        if dist:
            q=c*2**trees
            for k in ks: q*=2**(k+1)-4
            out['author ok' if q==cnt else 'author BAD',tuple(sorted(ks)),trees]+=1
        out['general ok' if pred==cnt else 'general BAD','distinct' if dist else 'shared']+=1
        if pred!=cnt: out['ex',g,cnt,pred,mask]+=1
    return out
if __name__=='__main__':
    T=build(); print('table',len(T))
    tot=Counter()
    for N in range(5,int(sys.argv[1])+1):
        L=[(g,c,N) for g,c in load(N)]; t=Counter()
        with Pool(8) as p:
            for o in p.imap_unordered(one,L,chunksize=200): t.update(o)
        print(N,len(L),{str(k):v for k,v in t.items() if k[0]!='ex'} , [k for k in t if k[0]=='ex'][:5],flush=True)
