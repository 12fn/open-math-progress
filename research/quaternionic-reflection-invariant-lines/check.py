"""Direct quaternion matrices over Z[sqrt(3)]/4 (fixed denominator), no libraries."""
from itertools import product, permutations, combinations
from collections import Counter

# Coordinates are (real, i, j, k), followed by their sqrt(3) coefficients.
zero = (0,)*8
one = (4,)+zero[1:]
def neg(x):
    return tuple(-v for v in x)

def conj(x):
    return tuple(-v if i%4 else v for i,v in enumerate(x))

def dot(a,b,c,d):
    s = [0]*8
    for x,y in ((a,b),(c,d)):
        for m,u in enumerate(x):
            if not u: continue
            for n,v in enumerate(y):
                if not v: continue
                i,j = m%4,n%4
                sign = 1 if not i or not j or (j-i)%3==1 else -1
                s[m^n] += sign*u*v*(3 if m>=4 and n>=4 else 1)
    assert all(v%4==0 for v in s)
    return tuple(v//4 for v in s)

def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return dot(a,e,b,g),dot(a,f,b,h),dot(c,e,d,g),dot(c,f,d,h)

def star(x):
    a,b,c,d=x
    return conj(a),conj(c),conj(b),conj(d)

I = one,zero,zero,one
gens = []
for signs in product((-1,1),repeat=3):
    q = (-1,)+signs
    a = neg(q)+zero[:4]
    c = zero[:4]+q
    gens.append((a,neg(c),c,a))
G = [I]
for x in G:
    for g in gens:
        y = mul(x,g)
        if y not in G: G.append(y)
assert len(G)==72 and all(mul(x,star(x))==I for x in G)
pos = {g:i for i,g in enumerate(G)}
table = [[pos[mul(x,y)] for y in G] for x in G]
S = frozenset(i for i,(a,b,c,d) in enumerate(G) if b==c==zero and a==d)
assert len(S)==24
for g in gens:
    assert g!=I and mul(mul(g,g),g)==I
    # (I+g+g^2)/3 projects onto the fixed space, real trace of each
    # quaternion diagonal block equals four times its real part.
    assert all(x[4]==0 for h in (g,star(g)) for x in (h[0],h[3]))
    assert sum(h[0][0]+h[3][0] for h in (I,g,star(g)))==3*4

# Real trace of conjugation on traceless Hermitian matrices.
basis = [(one,zero,zero,neg(one))]
for i in range(4):
    u = tuple(4*int(i==j) for j in range(8))
    basis.append((zero,conj(u),u,zero))
def trace(g):
    images = [mul(mul(g,x),star(g)) for x in basis]
    def part(k):
        return images[0][0][k]+sum(images[i+1][2][i+k] for i in range(4))
    assert part(4)==0 and part(0)%4==0
    return part(0)//4

def subgroups(t):
    groups = {frozenset([0]):()}
    queue = list(groups)
    for h in queue:
        done=set(h)
        for x in range(len(t)):
            if x in done: continue
            gs=groups[h]+(x,)
            elements=list(h)
            seen=set(h)
            for y in elements:
                for z in gs:
                    v=t[y][z]
                    if v not in seen:
                        elements.append(v)
                        seen.add(v)
            done.update(t[y][x] for y in h)
            k=frozenset(seen)
            if k not in groups:
                groups[k]=gs
                queue.append(k)
    return queue

def enumerate_max(t,chars):
    sub=subgroups(t)
    dims={}
    for h in sub:
        n=sum(chars[i] for i in h)
        assert n>=0 and n%len(h)==0
        if n: dims[h]=n//len(h)
    assert max(map(len,dims))<len(t)
    maximal={h:d for h,d in dims.items() if not any(h<k for k in dims)}
    print(len(t),'group elements,',len(sub),'subgroups, maximal reducible by (size, fixed dim)',Counter((len(h),d) for h,d in maximal.items()))
    return sub,maximal

sub,maximal=enumerate_max(table,list(map(trace,G)))
assert maximal[S]==2 and not any(S<h and len(h)<72 for h in sub)
assert max(map(len,maximal))==24
for a,b in [(0,1),(1,0),(1,1),(1,-1),(2,3)]:
    def fixes(g):
        x,y,z,w=g
        return all(b*(a*r+b*s)==a*(a*t+b*u) for r,s,t,u in zip(x,y,z,w))
    assert frozenset(i for i,g in enumerate(G) if fixes(g))==S

# Independent six-point model. Work projectively, enumerating A5 on its six Sylow fives.
def compose(x,y):
    return tuple(x[i] for i in y)
A=[p for p in permutations(range(5))
   if sum(i>j for i,j in combinations(p,2))%2==0]
cycles=set()
for x in A[1:]:
    powers=[A[0]]
    while compose(x,powers[-1])!=A[0]: powers.append(compose(x,powers[-1]))
    if len(powers)==5: cycles.add(frozenset(powers))
cycles=sorted(cycles,key=sorted)
assert len(cycles)==6
action=[]
for x in A:
    y=tuple(x.index(i) for i in range(5))
    action.append(tuple(cycles.index(frozenset(compose(compose(x,p),y) for p in c)) for c in cycles))
assert len(set(action))==60
t=[[A.index(compose(x,y)) for y in A] for x in A]
chars=[sum(i==j for i,j in enumerate(p))-1 for p in action]
sub,maximal=enumerate_max(t,chars)
V=frozenset(i for i,x in enumerate(A) if x[4]==4 and compose(x,x)==A[0])
assert len(V)==4 and maximal[V]==2
assert sorted(len(h) for h in sub if V<h)==[12,60]
print('V4 orbit sets',sorted(set(tuple(sorted({action[i][j] for i in V})) for j in range(6))))

# In quaternionic dimension three, a proper invariant subspace or its
# complement is a line. Fixed traceless Hermitian dimension > 0 detects
# reducibility by the spectral theorem. A repeated line forces dimension
# at least 3 (two diagonal differences and an off-diagonal intertwiner).
def signed3(full,cyclic):
    def compose3(x,y):
        return tuple(x[abs(i)-1]*(1 if i>0 else -1) for i in y)
    group=[]
    for p in permutations((1,2,3)):
        if cyclic and p not in ((1,2,3),(2,3,1),(3,1,2)): continue
        for a,b,c in product((1,-1),repeat=3):
            if full or a*b*c==1:
                group.append((p[0]*a,p[1]*b,p[2]*c))
    def char(x):
        # One real dimension per diagonal entry, four per unordered pair.
        # A reversed pair acts by signed conjugation, whose trace is -2.
        result=sum(abs(j)==i for i,j in enumerate(x,1))-1
        for i,j in combinations((1,2,3),2):
            a,b=x[i-1],x[j-1]
            sign=1 if a*b>0 else -1
            if (abs(a),abs(b))==(i,j): result+=4*sign
            if (abs(a),abs(b))==(j,i): result-=2*sign
        return result
    t=[[group.index(compose3(x,y)) for y in group] for x in group]
    sub,maximal=enumerate_max(t,list(map(char,group)))
    if cyclic:
        r=group.index((2,3,1))
        assert maximal[frozenset((0,r,t[r][r]))]==4
    else:
        assert max(maximal.values())<=2

signed3(False,True)
signed3(False,False)
signed3(True,False)
