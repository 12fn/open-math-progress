"""Standalone direct verifier. Python >= 3.9, standard library, no search imports."""
from pathlib import Path
from itertools import combinations
import sys

def require(test, reason):
    if not test:
        raise ValueError(reason)

# Polynomial convolution followed by long division in GF(2)[T].
def product(i,j):
    p=0
    for bit in range(7):
        if i & (1<<bit):
            p ^= j<<bit
    while p>=128:
        p ^= 0b10000011 << (p.bit_length()-8)
    return p

K=range(128)
M=[[product(i,j) for j in K] for i in K]
for i in range(1,128):
    require(1 in M[i], "nonunit")
S=[M[i][i] for i in K]
Q=[S[S[i]] for i in K]
def trace(i):
    val=0
    for _ in range(7):
        val ^= i
        i=S[i]
    require(val in (0,1),"trace")
    return val
Tr=list(map(trace,K))

def sites(data):
    seeds=[tuple(map(int,line.split())) for line in data.splitlines()]
    require(len(seeds)==15,"need 15 triples")
    D=[]
    for line in seeds:
        require(len(line)==3 and all(v in K for v in line),"bad triple")
        x,a,b=line
        for _ in range(1 if x==0 else 7):
            D.append((x,a,b))
            x,a,b=S[x],S[a],S[b]
        require((x,a,b)==line,"orbit closure")
    require(len(D)==99 and len({x for x,a,b in D})==99,"site count or collision")
    return D

def table(a,b):
    def B(v,w):
        return Tr[M[a][M[v][S[w]] ^ M[w][S[v]]] ^
                  M[b][M[v][Q[w]] ^ M[w][Q[v]]]]
    # each value tested against a polynomial basis
    radical=[v for v in K if not any(B(v,1<<j) for j in range(7))]
    require(radical==[0,1],"wrong radical")
    return B

def rank(words):
    W=list(words)
    count=0
    while W:
        x=max(W)
        if not x:
            break
        W=[min(y,y^x) for y in W]
        count+=1
    return count

def check(data, witness, verbose=True):
    errors=[list(map(int,line.split())) for line in witness.splitlines()]
    require(len(errors)==5, "need five errors")
    D=sites(data)
    # a nested flag: nonconstant coefficients in order 1,t,...,t^6
    monomials=[(j,1<<u) for j in range(7) for u in range(7)
               if (j,u)!=(0,0)]
    require(len(monomials)==48,"dimension")
    pairs=list(combinations(range(48),2))
    gram=[0]*len(pairs)
    columns=[]
    syndromes=[0]*5
    for r,row in enumerate(errors,3):
        require(len(row)==r+2 and row[0]==r, "wrong error length or index")
        require(all(2<=v<128 and v%2==0 for v in row[1:]), "error support")
    am=[0]*19
    bm=[0]*31
    for pos,(x,a,b) in enumerate(D):
        B=table(a,b)
        p=[1]
        for _ in range(30):
            p.append(M[p[-1]][x])
        for j in range(19):
            am[j] ^= M[a][p[j]]
        for j in range(31):
            bm[j] ^= M[b][p[j]]
        vals=[M[c][p[j]] for j,c in monomials]
        for ei,row in enumerate(errors):
            if pos+1<len(row):
                syndromes[ei] ^= sum(B(row[pos+1],v)<<i for i,v in enumerate(vals))
        for i,(u,v) in enumerate(pairs):
            gram[i] ^= B(vals[u],vals[v])
        columns.append([sum(((v>>j)&1)<<i for i,v in enumerate(vals)) for j in range(1,7)])
    require(not any(gram),"commutation")
    require(not any(am+bm),"moments")
    for r,k in [(3,92),(4,90),(5,87),(6,85),(7,83)]:
        m=3*(99-k)
        require(7*r-1<=m<=6*(r+1),"row budget")
        require(len([j for j,c in monomials[:m] if j<r])==7*r-1,"low powers")
        def restricted(blocks):
            return rank(v & ((1<<m)-1) for block in blocks for v in block)
        require(restricted(columns[r+1:])==m,"rank on complement")
        require(restricted(columns[:r])==6*r,"first r blocks")
        defect=6*(r+1)-restricted(columns[:r+1])
        require(defect==(6 if r==7 else 3),"first r+1 blocks")
        require(syndromes[r-3]%2**m==0,"logical error fails a check")
        # Numerical hypotheses, including the final contradiction of the upper proof.
        d=r+1
        require(2<=d<=8 and k+2*d>=99 and 1+63*(99-d+2)>4096,"upper bound")
        if verbose:
            print(f"[[99,{k},{r+1}]]_8: {m} independent commuting checks, defect {defect} on first {r+1}, full rank off them")
    if verbose:
        print("PASS: 99 sites, local radicals, 1128 pairings and ranks. See proof.md for interpolation and optimality.")

if __name__=="__main__":
    check(Path(sys.argv[1] if len(sys.argv)>1 else "orbits.txt").read_text(),
          Path(sys.argv[2] if len(sys.argv)>2 else "words.txt").read_text())
