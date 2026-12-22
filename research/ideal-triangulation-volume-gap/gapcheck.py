"""Independent proof verifier: exhaustive oriented face gluings in local.py,
and rigorously evaluated supporting planes. No numerical optimisation."""
from functools import lru_cache
from itertools import product
from metrics import constants,lob,arb,fmpq,require,ROOT,json
from local import stars,assignments,boundary,complete,pieces,attach

# Starting stars, distinct supports used, nodes in the last stage. A search
# that skips part of the enumeration gives other numbers and is rejected.
COUNTS=(141,224,18306)

@lru_cache(None)
def support(w):
    # integer millionths, constant shift irrelevant
    if w[0]==w[2]:return arb(0)
    h=[arb(fmpq(a,10**6)) for a in w]
    s=[u.exp() for u in h]
    cost=-3*lob(arb.pi()/3)
    for i,a in enumerate(s):
        b,c=s[i-1],s[i-2]
        require(a<b+c,'side inequality')
        theta=((b*b+c*c-a*a)/(2*b*c)).acos()
        cost+=lob(theta)+h[i]*(theta-arb.pi()/3)
    return cost

def K(row):
    w=sorted(row)
    return support(tuple(x-w[0] for x in w))

@lru_cache(None)
def outside(q):
    if not q:return arb(0)
    cap=K([-2*q,0,0])/2+arb('1e-30')
    for r in product(range(3),repeat=3):
        if sum(r):
            require(K([-q*x for x in r])<sum(r)*cap,'outside cost')
    return cap

def incidence(m,U):
    # Columns for all closed edges in order of degree, then first local edge.
    cols=sorted((len(x),min(x),x) for x,c in pieces(m,U) if c)
    require(cols[0][0]==5 and cols[-1][0]==7 and
            all(d==6 for d,_,_ in cols[1:-1]),'closed degrees')
    R=[[[0]*len(cols) for j in range(3)] for i in range(m)]
    for k,(_,_,x) in enumerate(cols):
        for i,(a,b) in x:R[i][(a^b)-1][k]+=1
    return R

def check_gap(doc=None):
    v,loss=constants()
    limit=arb(fmpq(78,1000))
    require(5*loss>limit and limit<v,'case split')
    if doc is None:doc=json.loads((ROOT/'supports.json').read_text())
    simple,full=doc
    used=set()
    def prove(R,short):
        if short:
            pairs=sorted(sorted((a[0],a[-1]) for a in row) for row in R)
            k='.'.join(''.join(str(x)+str(y) for x,y in row) for row in pairs)
            if k not in simple:return False
            if k in used:return True
            i,j=simple[k]
            y=[i*10000,-j*10000]
            R=pairs
            remain=7-sum(b for row in pairs for a,b in row)
            require(0<=remain<=7 and j>=0,'missing long incidences')
            extra=remain*outside(-y[1])
        else:
            k=json.dumps(R,separators=(',',':'))
            if k not in full:return False
            if k in used:return True
            y=full[k]
            extra=0
        require(len(y)==len(R[0][0]) and all(type(u)==int for u in y),'dimension')
        cost=sum(K([sum(a*b for a,b in zip(z,y)) for z in row]) for row in R)
        require((y[0]-y[-1])*arb.pi()/3000000-cost-extra>limit,'weak support')
        used.add(k)
        return True

    def finish(n,m,U,depth=0):
        nonlocal nodes
        nodes+=1
        chains=[]
        for x,c in pieces(m,U):
            if c:
                if len(x)!=6 and (0,(0,1)) not in x and not (x&long):return
            else:
                if len(x)>6:return
                chains.append(x)
        if prove(incidence(m,U),False):return
        require(chains and depth<30,'unproved leaf')
        for a,b in attach(n,m,U,max(chains,key=len)):
            finish(n,a,b,depth+1)

    nodes=0
    total=0
    for n,T in stars():
        total+=1
        if n==5:continue
        for R,long in assignments(n,T,True):
            if prove(R,True):continue
            for P in boundary(n,T,long):
                for m,U,L in complete(n,P,long):
                    if not prove(incidence(m,U),True):finish(n,m,U)
    require(used==set(simple)|set(full),'unused support')
    counts=total,len(used),nodes
    require(counts==COUNTS,'gap traversal counts')
    return counts

if __name__=='__main__':
    counts=check_gap()
    require(counts==(141,224,18306),'gap traversal counts')
    print('0.078 verified. Stars, distinct supports, final search nodes:',counts)
