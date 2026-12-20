"""Standalone, offline certificate checker. Only Python's standard library."""
import hashlib
import json
import sys
from collections import Counter
from itertools import product
from pathlib import Path

def require(ok, why):
    if not ok:
        raise ValueError(why)

def cycle(n):
    return {tuple(sorted([i,(i+1)%n])) for i in range(n)}

def inputs():
    source=Path("graphs.txt").read_bytes()
    require(hashlib.sha256(source).hexdigest()=="88b6ddece775feae1f4ed4b69839d18cf95435debc706c7f5ade333a400332b2","changed inputs")
    graphs={"8":(5,cycle(5))}
    for line in source.decode().splitlines():
        number,name,interval,*tokens=line.split()
        n=int(number)
        require(name not in graphs and interval in (["3<4"] if n==7 else ["4<5","4<6"]),"row")
        edges={tuple(map(int,s)) for s in tokens}
        require(len(edges)==len(tokens) and all(0<=u<v<n for u,v in edges),"edge list")
        graphs[name]=(n,edges)
    for name in ["40","288"]:
        n,E=graphs[name]
        seen={0}
        for _ in range(n):
            for a,b in E:
                if a in seen or b in seen:seen.update([a,b])
        require(len(seen)==n and all(sum(i in e for e in E)==2 for i in seen),"not a cycle")
    from itertools import combinations
    ring=signs(*graphs['288'])
    for pair in combinations(range(9),2):full(ring,pair)
    return graphs

def signs(n,E):
    return {b:(-1)**sum(b[i]*b[j] for i,j in E) for b in product((0,1),repeat=n)}

def full(T,A):
    # Encode the real +/- rows by bit strings and test pairwise orthogonality.
    rows={}
    for b,s in T.items():
        r=tuple(b[i] for i in A)
        rows[r]=2*rows.get(r,0)+(s<0)
    require(len(rows)==2**len(A),"row count")
    L=list(rows.values())
    for j,x in enumerate(L):
        for y in L[:j]:
            require((x^y).bit_count()*2*len(L)==len(T),"nonorthogonal rows")

def inspect(T,v,S,P):
    n=len(P)
    V=set(range(n))
    require(len(T)==2**n and all(a in 'IXYZ' for a in P),"word length or alphabet")
    require(sorted(set(S))==S and len(S)==n//2+1 and set(S)<=V and v in S and P[v]!='I',"bad split")
    require(all(P[j]=='I' for j in V-set(S)),"word leaks across cut")
    full(T,sorted(set(S)-{v}))
    full(T,sorted(V-set(S)))
    # Y acts like XZ up to i. Global phase is immaterial for a check.
    values=set()
    for b,s in T.items():
        dest=tuple(bit^int(a in 'XY') for a,bit in zip(P,b))
        values.add(s*T[dest]*(-1)**sum(bit for a,bit in zip(P,b) if a in 'ZY'))
    require(len(values)==1,"not a Pauli eigenstate")

def opposite(P,Q):
    return any(a!=b and 'I' not in (a,b) for a,b in zip(P,Q))

def lower(n,T,obj):
    v=obj['v']
    require(set(obj)=={'v','groups','lower'} and 0<=v<n and set(obj['groups'])==set('XYZ'),"format")
    def needed(r):
        q=3*2**(n//2-1)-r
        return sum(2*(q+len(group)-1) for group in obj['groups'].values() if group)
    for axis,group in obj['groups'].items():
        require(len(group)<=2,"too many words")
        for P,S in group:
            inspect(T,v,S,P)
            require(P[v]==axis and len(P)-P.count("I")>=2,"wrong axis")
        if len(group)==2: require(opposite(group[0][0],group[1][0]),"compatible pair")
    b=next(r for r in range(3*2**(n//2-1)+1) if needed(r)<=r)
    require(b==obj['lower'],"wrong lower bound")
    return b

def heptagon(proof):
    # Independently derive the three local implications used in the proof.
    T=signs(7,cycle(7))
    G={a:[] for a in 'XYZ'}
    for S,P,Q in proof:
        inspect(T,0,S,P)
        inspect(T,0,[0]+sorted(set(range(7))-set(S)),Q)
        require(P[0]==Q[0],"bad dual")
        G[P[0]].append((P,Q))
    for a in 'XZ':
        words=sum((list(pair) for pair in G[a]),[])
        require(any(opposite(x,y) for x in words for y in words),"singleton allowed")
    # For a double X, a compatible selection of one side per pair must force Z neighbours.
    require(len(G['X'])==2,"X count")
    for selection in product(*G['X']):
        if not any(opposite(x,y) for x in selection for y in selection):
            require(all(any(w[j]=='Z' for w in selection) for j in (1,6)),"X propagation")
    require(len(G['Y'])==1 and len(G['Z'])==2,"pair count")
    P,Q=G['Y'][0]
    require(all(a in (p,q) for a,p,q in zip('YYXXXXY',P,Q)),"Y propagation")
    # Only six Pauli eigenrays and a catch-all category are needed.
    for counts in product(range(1,5),repeat=6):
        if sum(counts)>11 or min(counts[:4])<2:continue
        require(min(counts[4:])==1 and (max(counts[:2])<=2 or max(counts[4:])==1),"count implication")

def mul(z,w):
    a,b=z
    c,d=w
    return (a*c-b*d,a*d+b*c)
def upper(n,T,terms):
    require(len(terms)==3*2**(n//2-1),"term count")
    for line in terms:
        require(len(line)==n and all(len(f)==2 and all(len(z)==2 and all(type(t)==int for t in z) for z in f) for f in line),"factor")
    scales=set()
    for bits,sign in T.items():
        x=y=0
        for line in terms:
            z=(1,0)
            for factor,b in zip(line,bits):
                z=mul(z,factor[b])
            x+=z[0]
            y+=z[1]
        scales.add((x*sign,y*sign))
        require(len(scales)==1 and (0,0) not in scales,"product sum is not proportional")

def leaf(E,cert):
    j,words=cert
    require([(a,b) for a,b in E if a==0]==[(0,j)],"not the claimed leaf")
    V=sorted(set(range(7))-{0,j})
    # Directly extract both core branches after the leaf Hadamard.
    T=signs(7,E)
    A,B={},{}
    for b,s in T.items():
        if b[0]==1:continue
        c=list(b)
        c[0]=1
        require(T[tuple(c)]==s*(-1)**b[j],"bad leaf encoding")
        (A,B)[b[j]][tuple(b[i] for i in V)]=s
    affected=[]
    seen=set()
    for w in words:
        S=tuple(i for i,a in enumerate(w) if a!='I')
        require(len(S)==3 and S not in seen,"triple duplication")
        seen.add(S)
        for T0 in [A,B]:
            for v in S:inspect(T0,v,list(S),w)
        # Opposite parity iff the two rank-four row spaces are orthogonal.
        # Use direct test of all 8 rows on the triple vs pair+selector.
        x={b+(0,):s for b,s in A.items()}
        x.update({b+(1,):s for b,s in B.items()})
        try:full(x,S)
        except ValueError:continue
        affected.append(w)
    require(len(seen)==10,"missing triple")
    for a in range(5):
        for b in range(5):
            if a!=b:
                require({w[a] for w in words if w[a]!='I' and w[b]!='I'}==set('XYZ'),"axes at pair")
    require(any(opposite(x,y) for x in affected for y in affected),"no conflicting affected checks")
    examples={1:['ZZIIX','YIIXY'],4:['YYIIX','IXYIY'],6:['YYXII','XZIZI']}
    require(set(examples[j])<=set(affected) and opposite(*examples[j]),"affected examples")
    # Second check of the two-product count. D marks unequal local rays.
    # Hit = either term matches that triple. Each term's hits are compatible.
    subsets=[set()]
    for w in words:
        subsets += [s|{w} for s in subsets if all(not opposite(x,w) for x in s)]
    require(max(map(len,subsets))<=2,"hit bound")
    for mask in range(1,31):
        # A common site in a nonidentical triple must match its axis.
        D={i for i in range(5) if mask>>i&1}
        require(any(len({w[i] for w in words if w[i]!='I' and any(w[j]!='I' for j in D)})>=2
                    for i in set(range(5))-D),"common site test")
    for s in subsets:
        for t in subsets:
            unhit=set(words)-s-t
            forced={i for i in range(5) if len({w[i] for w in unhit}-{'I'})>=2}
            # At such a site both products use the same Pauli axis, the
            # third axis for every pair of distinct unhit axes.
            require(any(len({w[i] for w in unhit}-{'I'})==3
                        or any(w[i] in {u[i] for u in unhit}-{'I'} for w in s|t)
                        for i in forced),"unresolved pair of products")


def prism(E,cert):
    j,*V=cert
    require(sorted([0,1]+cert)==list(range(9)),"invalid permutation")
    require({e for e in E if min(e)<2}=={(0,j),(1,j)},"wrong leaf pair")
    core={(a,b) for a in range(6) for b in range(a+1,6) if tuple(sorted([V[a],V[b]])) in E}
    expected={(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)}
    require(core==expected,"not a prism")
    # Verify the two diagonal branches after Hadamards on sites 0,1.
    T=signs(9,E)
    branches=[{},{}]
    for bits,s in T.items():
        if bits[0] or bits[1]:continue
        for x,y in product([0,1],repeat=2):
            require(T[(x,y)+bits[2:]]==s*(-1)**((x+y)*bits[j]),"branch signs")
        branches[bits[j]][tuple(bits[i] for i in V)]=s
    require(branches[0]==signs(6,expected),"branch 0")
    for b,s in branches[0].items():
        require(branches[1][b]==s*(-1)**sum(b[i] for i,k in enumerate(V) if tuple(sorted((j,k))) in E),"branch 1")
    from itertools import combinations
    for P in combinations(range(6),3):
        for A in branches:full(A,P)

def main(root):
    graphs=inputs()
    def load(name):return json.loads((root/(name+'.json')).read_text())
    cuts,sums=load('cuts'),load('products')
    require(graphs.keys()==cuts.keys() and sums.keys()<=graphs.keys(),"missing or extra ID")
    heptagon(load('heptagon'))
    leaves=load('leaves')
    require(set(leaves)=={'39','41','45'},"leaf IDs")
    for name,cert in leaves.items():leaf(graphs[name][1],cert)
    special=load('prism')
    require(set(special)=={'487','533'},"prism IDs")
    for name,cert in special.items():prism(graphs[name][1],cert)
    counts=Counter()
    output=[]
    for name,(n,E) in graphs.items():
        T=signs(n,E)
        b=lower(n,T,cuts[name])
        if name=='40' or name in leaves:b=max(12,b)
        u=None
        if name in sums:
            upper(n,T,sums[name])
            u=len(sums[name])
            require(b<=u,"contradiction")
        counts[n,b,u]+=1
        output.append((name,b,u))
    require(counts==Counter({(5,6,6):1,(7,12,12):6,(9,21,24):43,(9,22,24):70,(9,22,None):43,(9,16,24):2}),"summary mismatch")
    require({id for id,b,u in output if b in (6,12,16)}=={'8','39','40','41','42','44','45','487','533'},"ID mismatch")
    for name,b,u in output:print(name,b,u or '-')
    print("Verified",counts)
if __name__=="__main__":
    main(Path(sys.argv[1] if len(sys.argv)>1 else '.'))
