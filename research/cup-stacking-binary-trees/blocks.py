# Enumerate all populations (multisets of (size,height)) reachable inside one block T_K by internal moves.
import sys, pickle
from cs import dist, subtree
def block_pops(K):
    V=subtree(1,K); n=len(V); idx={v:i for i,v in enumerate(V)}
    D=[[dist(a,b) for b in V] for a in V]
    hgt=[K-(v.bit_length()-1) for v in V]
    start=tuple([1]*n); seen={start:None}; fr=[start]
    while fr:
        nf=[]
        for s in fr:
            for i in range(n):
                k=s[i]
                if not k: continue
                for j in range(n):
                    if j!=i and s[j] and D[i][j]==k:
                        t=list(s); t[j]+=k; t[i]=0; t=tuple(t)
                        if t not in seen: seen[t]=(s,(V[i],V[j])); nf.append(t)
        fr=nf
    pops={}
    for s in seen:
        p=tuple(sorted((s[i],hgt[i]) for i in range(n) if s[i]))
        if p not in pops: pops[p]=s
    def moves(s):
        out=[]
        while seen[s] is not None:
            s,m=seen[s]; out.append(m)
        return out[::-1]
    return {p:moves(s) for p,s in pops.items()}
if __name__=="__main__":
    K=int(sys.argv[1]); P=block_pops(K)
    print(K,len(P))
    pickle.dump(P,open(f"blocks{K}.pkl","wb"))
    if K<=2:
        for p in sorted(P,key=len): print(p)
    else:
        for p in sorted(P,key=len)[:60]: print(p)
