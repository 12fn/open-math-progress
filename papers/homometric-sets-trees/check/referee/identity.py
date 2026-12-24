# Referee's test of the group on six legs (Lemmas 4 and 5), from distances only, no polynomial identities
import random, sys
from collections import Counter
random.seed(20261222)
def legal(a,b,d,e):
    F={2*a,2*b,2*(a+b)}; G={2*d,2*e,2*(d+e)}
    return a!=b and d!=e and not ({d,e,d+e,abs(d-e)}&F) and not ({a,b,a+b,abs(a-b)}&G)
def offsets(a,b,d,e):
    """offs[leg][side] : list of 4 offsets"""
    offs=[]
    for (A,B_,D,E,extra) in ((a,b,d,e,0),(d,e,a,b,1)):
        for w in (B_,-A-B_,A):
            offs.append([[i*D+j*E+(-1)**(i+j+s+extra)*w for i in (0,1) for j in (0,1)] for s in (0,1)])
    return offs
def choose_C(offs,L):
    Delta=set()
    for o in offs:
        al=o[0]+o[1]
        Delta|={x-y for x in al for y in al}
    cand=range(L//4+1,3*L//4+1); dead=set(); C=[]
    for c in cand:
        if c in dead: continue
        C.append(c); dead|={c+t for t in Delta}
    return C,len(Delta),len(cand)
def build(a,b,g,d,e,C):
    pos=[0,a,a+b,a+b+g,a+b+g+d,a+b+g+d+e]
    offs=offsets(a,b,d,e)
    return [[(pos[k],c+o) for k in range(6) for c in C for o in offs[k][s]] for s in (0,1)]
def dist(p,q):
    return abs(p[1]-q[1]) if p[0]==q[0] else p[1]+q[1]+abs(p[0]-q[0])
def dm(X): return Counter(dist(X[i],X[j]) for i in range(len(X)) for j in range(i))
def balanced(A,B):
    return (dm(A)==dm(B), Counter(y+x for x,y in A)==Counter(y+x for x,y in B), Counter(y-x for x,y in A)==Counter(y-x for x,y in B))
if __name__=="__main__":
    ok=0; minratio=9; 
    while ok<4000:
        m=random.choice([4,6,10,20,60])
        a,b,g,d,e=[random.randint(1,m) for _ in range(5)]
        if not legal(a,b,d,e): continue
        W=a+b+g+d+e; L=random.randint(4*W,4*W+random.choice([0,3,50,400]))
        offs=offsets(a,b,d,e); C,dl,nc=choose_C(offs,L)
        assert C and dl<=384 and nc>=L/3 and len(C)*1152>=L
        if len(C)>8: C=sorted(random.sample(C,8))      # any subset of C is fine too
        A,B=build(a,b,g,d,e,C)
        assert len(set(A))==len(A)==24*len(C)==len(set(B)) and not set(A)&set(B)
        assert all(1<=y<=L for _,y in A+B)
        assert balanced(A,B)==(True,True,True),(a,b,g,d,e,C)
        minratio=min(minratio,1); ok+=1
    print("legal random sextuples checked:",ok)
    # arbitrary C as multiset of bases, no legality: identity must hold formally as multisets
    for _ in range(1500):
        a,b,g,d,e=[random.randint(1,12) for _ in range(5)]
        # signed formal check: distances y+y'+dx on different legs, defect as Laurent counter
        C=[random.randint(100,200) for _ in range(random.randint(1,4))]
        A,B=build(a,b,g,d,e,C)
        assert dm(A)==dm(B)
    print("arbitrary C / illegal gaps, multiset identity: 1500 ok")
    # teeth: mutate one sign / one offset, expect failure
    bad=0
    for _ in range(300):
        while True:
            a,b,g,d,e=[random.randint(1,15) for _ in range(5)]
            if legal(a,b,d,e): break
        A,B=build(a,b,g,d,e,[100]); 
        k=random.randrange(24); A[k]=(A[k][0],A[k][1]+1)
        bad+= balanced(A,B)!=(True,True,True)
        A,B=build(a,b,g,d,e,[100]); A2=[p for p in A if p[0]<=a+b]; B2=[p for p in B if p[0]<=a+b]
        assert dm(A2)!=dm(B2)   # single triple alone really has a defect
    print("mutations detected",bad,"/300; single triple never homometric")
    # availability: true worst index over adversarial position sets
    worst=0
    for a in range(1,41):
        for b in range(1,41):
            if a==b: continue
            F={2*a,2*b,2*(a+b)}; E=F|{x//2 for x in (a,b,a+b,abs(a-b)) if x%2==0}
            for d in range(1,170):
                if d in E: continue
                ex={v for v in range(1,600) if v in E or v==d or d+v in E or abs(d-v) in F}
                # legal() must be exactly the complement
                sk=len([x for x in E if x<d]); 
                idx=(4 if True else 3)+1+sk+1+len(ex)+1
                worst=max(worst,idx)
                for v in (1,2,3,5,8,13,30): assert legal(a,b,d,v)==(v not in ex)
    print("worst index needed (allowing one skip for r):",worst)
    # and directly: random/dense 32-subsets
    def pick(P):
        P=sorted(P); p,q=P[0],P[1]; i=2
        while P[i]-q==q-p: i+=1
        r=P[i]; s=P[i+1]
        a,b=q-p,r-q; F={2*a,2*b,2*(a+b)}; E=F|{x//2 for x in (a,b,a+b,abs(a-b)) if x%2==0}
        j=i+2
        while P[j]-s in E: j+=1
        t=P[j]; k=j+1
        while not legal(a,b,t-s,P[k]-t): k+=1
        return [p,q,r,s,t,P[k]],k+1
    mx=0
    for _ in range(100000):
        span=random.choice([32,34,40,64,200]); P=random.sample(range(span),32); six,k=pick(P); mx=max(mx,k)
    print("random 32-sets: always found, max index",mx)
