"""Checks for the page. Python 3.9, no libraries, a few seconds. Exact integers only."""
import itertools, math, random
random.seed(1)

# ---------- graphs as lists of neighbour bit masks ----------
def comp(N): n=len(N); return [((1<<n)-1)&~N[i]&~(1<<i) for i in range(n)]
def dom(N):
    n=len(N); full=(1<<n)-1; C=[N[i]|1<<i for i in range(n)]
    def go(c,k):
        if c==full: return True
        if k==0: return False
        v=next(i for i in range(n) if not c>>i&1)
        return any(go(c|C[x],k-1) for x in range(n) if C[v]>>x&1)
    k=0
    while not go(0,k): k+=1
    return k
def mat(N):
    memo={0:0}
    def go(left):
        if left in memo: return memo[left]
        v=left.bit_length()-1; rest=left&~(1<<v); b=go(rest); w=N[v]&rest
        while w:
            x=w&-w; w^=x; b=max(b,1+go(rest&~x))
        memo[left]=b; return b
    return go((1<<len(N))-1)
def data(N): return len(N),dom(N),dom(comp(N)),mat(N)
def lemmas(N):
    """the inequality, the order bound and the two degree bounds of Lemma 1"""
    n,a,b,m=data(N); p,q=a-1,b-1; d=[bin(x).count('1') for x in N]; ok=p*q<=m
    if p>=1 and q>=1:
        rook=(n,p,q)==(9,2,2)
        ok=ok and n>=2*p*q+(1 if rook else 2) and min(d)>=(q-1)*p+1 and n-1-max(d)>=(p-1)*q+1
        if q>=2: ok=ok and all(bin(N[i]&N[j]).count('1')>=(q-2)*p+1 for i in range(n) for j in range(i))
        if m==p*q: ok=ok and rook
    return ok
def rook(r,s): return [sum(1<<(x*s+y) for x in range(r) for y in range(s) if (x==i)!=(y==j)) for i in range(r) for j in range(s)]
def circ(n,S): return [sum(1<<((i+d)%n) for d in range(1,n) if min(d,n-d) in S) for i in range(n)]
def paley(n): S={x*x%n for x in range(1,n)}; return [sum(1<<j for j in range(n) if (i-j)%n in S) for i in range(n)]

print('1. All labelled graphs with 1 to 6 vertices:',end=' ')
c=0
for n in range(1,7):
    E=list(itertools.combinations(range(n),2))
    for s in range(1<<len(E)):
        N=[0]*n
        for k,(i,j) in enumerate(E):
            if s>>k&1: N[i]|=1<<j; N[j]|=1<<i
        assert lemmas(N); c+=1
print(c,'graphs, the theorem and Lemma 1 hold')
print('2. Larger graphs: name, vertices, gamma, gamma of the complement, product, matching number')
for name,N in (('rook 3 x 3',rook(3,3)),('rook 3 x 4',rook(3,4)),('rook 4 x 4',rook(4,4)),('Paley 13',paley(13)),('Paley 17',paley(17)),
               ('pentagon',circ(5,{1}))):
    n,a,b,m=data(N); assert lemmas(N); print('  ',name,n,a,b,(a-1)*(b-1),m)
c=0; big=0
for n in range(8,15):
    for r in range(25):
        S={d for d in range(1,n//2+1) if random.random()<.45}; N=circ(n,S); assert lemmas(N); c+=1; big+=min(dom(N),dom(comp(N)))>=3
print('   random circulant graphs with 8 to 14 vertices:',c,'all right;',big,'of them with both numbers at least 3')

print('3. Section 3, p, q >= 3: is n <= 2pq + 1 possible in inequality (2)?')
def survivors(p,q):
    A,B=(q-2)*p+1,(p-2)*q+1; out=[]
    for n in range((p+1)*(q+1),2*p*q+2):
        N=n-1
        for x in range((q-1)*p+1,N+1):
            for y in range((p-1)*q+1,N-x+1):
                if x*(N-y-1)>=A*N and y*(N-x-1)>=B*N: out.append((n,x,y))
    return out
for p in range(3,9):
    for q in range(p,9):
        s=survivors(p,q)
        if s: print('  ',(p,q),'(n, smallest degree in G, in H):',s)
        assert (p,q)==(3,3) or not s
f=lambda i,j:-9+6*i+6*j+2*i*i+2*j*j+16*i*j+4*i*j*(i+j)+(i*j)**2
for p in range(3,40):
    for q in range(3,40):
        AB=((q-2)*p+1)*((p-2)*q+1); assert AB-(p+q-1)**2==f(p-3,q-3); assert (AB>(p+q-1)**2)==(p+q>7)
print('   the product of the two constants exceeds (p+q-1)^2 except for p + q <= 7')

print('4. Section 3, p = 2: the rules r -> r*g/n and r -> r-2, with g = n-1-(smallest degree in H)')
def steps(n,g,r,j=1,rule=True):
    while r>0: r=min(r*g//n if rule else r,max(r-2,0)); j+=1
    return j
left=[(q,n) for q in range(3,60) for n in range(3*q+3,4*q+2) if steps(n,n-q-2,n-q-2)>q]
print('   pairs (q, n) with 3q+3 <= n <= 4q+1 that these rules do not exclude:',left)
assert left==[(3,12),(3,13),(4,15),(4,16),(4,17),(5,20),(5,21)]
for q in range(9,2000):                       # the general argument for q >= 9
    r=3*q-1
    for _ in range(3): r=3*r//4
    assert r<=2*q-8
def excluded(q,n,dmin,Dmax): return steps(n,n-1-dmin,n-1-Dmax)<=q
assert excluded(4,15,5,6) and excluded(3,12,5,6) and excluded(3,13,5,7) and excluded(4,16,6,6) and excluded(4,17,6,6)
assert 13*13//20==8 and 13*14//21==8 and steps(21,14,7,2)==5
print('   the bounds used for the seven pairs hold')

print('5. Section 5: the halving for q >= 3, r >= 2')
for r in range(2,60):
    m=3*r
    for _ in range(r): m=(m-1)//2 if m else 0
    assert m==0
print('   right for r < 60')

print('6. Planted errors (each false statement must be found false)')
R=rook(3,3); n,a,b,m=data(R)
assert not (a-1)*(b-1)+1<=m; print('   "the matching number is always larger than the product": false, 3 x 3 rook graph')
assert not a*b<=m; print('   "gamma times gamma of the complement is at most the matching number": false, same graph')
n,a,b,m=data(circ(6,{3})); assert not (a-1)*b<=m; print('   "(gamma - 1) times gamma of the complement": false, three separate edges:',a,b,m)
assert steps(21,14,14,rule=False)>5; print('   "the rule r -> r-2 alone is enough": false for q = 5, n = 21')
