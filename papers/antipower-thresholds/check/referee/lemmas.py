# the antipowers built in Lemmas 12 and 13, and the comparison of two block lengths in Lemma 14
import random
random.seed(11)
def prim(p):
    while True:
        c=[random.randrange(2) for _ in range(p)]
        if all(c[i:]+c[:i]!=c for i in range(1,p)): return c
def distinct(w,s,b,r): return len({tuple(w[s+i*b:s+(i+1)*b]) for i in range(r)})
cnt=0
# p>=r
for _ in range(3000):
    r=random.randint(4,8);p=random.randint(r,30);c=prim(p);s=random.randrange(p)
    w=[c[(s+t)%p] for t in range(r*(p+1))];assert distinct(w,0,p+1,r)==r;cnt+=1
# p=r-1 with right mismatch
for _ in range(3000):
    r=random.randint(4,9);p=r-1;c=prim(p);s=random.randrange(p);A=r*r+random.randrange(9)
    w=[c[(s+t)%p] for t in range(A)];w.append(1-c[(s+A)%p]);assert distinct(w,A+1-r*(p+1),p+1,r)==r;cnt+=1
# interior interval of least period r-2: every admissible overhang
for _ in range(1500):
    r=random.randint(4,8);p=r-2;c=prim(p);A=2*r**3+random.randrange(3*r*p)
    b=1+p
    while r*b<A+2 or b%p!=1%p: b+=1
    E=r*b-A
    mode=random.randrange(3)
    ext=lambda: [random.randrange(2) for _ in range(E)] if mode==0 else ([c[(t+random.randrange(p))%p] for t in range(E)] if mode==1 else [c[(t+mode2)%p] for t in range(E)])
    mode2=random.randrange(p)
    left=ext();right=ext();s=0
    left[-1]=1-c[(-1)%p]; right[0]=1-c[A%p]
    w=left+[c[t%p] for t in range(A)]+right
    for u in range(1,E):
        assert distinct(w,E-u,b,r)==r,(r,A,u);cnt+=1
# long prefix interval: p+1 blocks ending at first wrong letter are distinct
for _ in range(1000):
    r=random.randint(4,8);p=r-2;c=prim(p);T=4*r**4;A=T+random.randrange(50)
    b=2*r**3+1
    while b%p!=1%p:b+=1
    w=[c[t%p] for t in range(A)]+[1-c[A%p]];st=A+1-(p+1)*b;assert st>=0;assert distinct(w,st,b,p+1)==p+1;cnt+=1
print("Lemmas 12 and 13 constructions ok",cnt)
# two-length comparison: random words forced to satisfy both equalities
for _ in range(20000):
    r=random.randint(3,6);i=random.randrange(r-1);j=random.randrange(i+1,r);de=random.randint(1,4);b=random.randint(j*de+1,j*de+25);bb=b+de
    n=r*bb;par=list(range(n))
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    for q in range(b):par[f(i*b+q)]=f(j*b+q)
    for q in range(bb):par[f(i*bb+q)]=f(j*bb+q)
    I=range(i*bb,(i+1)*b);P=(j-i)*de
    assert all(f(t)==f(t+P) for t in I if t+P in I) and all(f(t)==f(t+(j-i)*b) for t in I)
    J=range(j*b+i*de,(j+1)*b);assert all(f(t)==f(t+P) for t in J if t+P in J) and J.start<=j*bb
print("two-length comparison ok")
