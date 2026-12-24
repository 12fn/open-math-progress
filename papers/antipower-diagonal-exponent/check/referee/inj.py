# The comparison in Section 3 (different primes need different distances) on long repetitive random words, with small X >= r.
# The control with X < r shows collisions, as it should.
import random
def primerange(a,b): return [q for q in range(max(a,2),b) if all(q%d for d in range(2,int(q**.5)+1))]
random.seed(9)
def run(r,X,h,words):
    Y=h*X; L=g=Y//2; n=2*r*Y; col=0; used=0; miss=0
    for _ in range(words):
        s=''
        pats=[''.join(random.choice('01') for _ in range(random.choice([1,2,3,5,7,12,30,60]))) for _ in range(3)]
        while len(s)<n:
            P=random.choice(pats); ln=random.randint(L//4,6*L); s+=(P*(ln//len(P)+1))[:ln]
        s=s[:n]; D={}
        # copies of marks
        cop=set()
        for m in range(0,(n-L)//L+1):
            t=m*L; x=s.find(s[t:t+L],t+1)
            while x!=-1: cop.add(x-t); x=s.find(s[t:t+L],x+1)
        for q in primerange(X+1,2*X+1):
            b=h*q; assert b>=2*L and r*b<=n
            seen={}
            ds={(j-i)*b for i in range(r) for j in range(i+1,r) if s[i*b:(i+1)*b]==s[j*b:(j+1)*b]}
            for d in ds:
                used+=1
                if d not in cop: miss+=1
                if d in D and D[d]!=q: col+=1
                D[d]=q
    return used,miss,col
for r,X,h in [(4,20,3),(6,30,2),(8,40,1),(10,25,4),(12,60,1),(20,21,2),(30,31,1)]: print('r,X,h',r,X,h,'equalities,missing,collisions',run(r,X,h,60))
print('control X<r', run(40,12,3,20))
# pure arithmetic: j h q = j' h q' with q!=q' primes >= r, j,j'<r
bad=0
for r in range(2,60):
    seen={}
    for q in primerange(r,4*r+2):
        for j in range(1,r):
            if seen.setdefault(j*q,q)!=q: bad+=1
print('arith collisions',bad)
