"""Independent exhaustive check. Run 'python frontier.py general' or 'python frontier.py oriented'.
No input data, no canonicalisation after the initial five-star. Python 3, numpy, python-flint.
"""
import sys
from itertools import permutations, combinations, combinations_with_replacement
from functools import cache
from collections import Counter
from math import pi
import numpy as np
from flint import arb,acb,ctx
ctx.prec=112
assert __debug__
general={'general':True,'oriented':False}[sys.argv[1]]
limit=arb(869 if general else 893)/10000
stats=Counter()
vertices=range(4)
P=list(permutations(vertices))
def odd(p):
    return sum(p[i]>p[j] for i,j in combinations(vertices,2))%2
inverse={p:tuple(p.index(i) for i in vertices) for p in P}
maps={(f,g):[p for p in P if p[f]==g and (general or odd(p))]
      for f in vertices for g in vertices}
assert all(len(x)==(6 if general else 3) for x in maps.values())
# Facet F=4*t+f. Its side missing g has port 4*F+g. An occurrence
# is the smaller of its two ports. Each open trail is stored both ways.
@cache
def single(t):
    d={}
    for f,g in combinations(vertices,2):
        a,b=16*t+4*f+g,16*t+4*g+f
        d[a]=b,0,(a,)
        d[b]=a,0,(a,)
    return d
@cache
def sew(f,p):
    pairs=[]
    for g in vertices:
        if f!=g:
            u,v=sorted(set(vertices)-{f,g})
            pairs.append((g,p[g],int(p[u]>p[v])))
    return pairs
# A state is n, paired facets, boundary trails, finished edge circles.
def connect(state,F,H,p,allow_flip=False):
    n,old,d0,done=state
    assert F!=H and F not in old and H not in old
    assert p[F%4]==H%4 and F<4*n and H//4<=n
    d=d0.copy()
    if H//4==n:
        d.update(single(n))
        n+=1
    bad=False
    for i,j,z in sew(F%4,p):
        a,b=4*F+i,4*H+j
        c,u,x=d.pop(a)
        e,v,y=d.pop(b)
        if c==b:
            assert e==a
            if u!=z:
                if not allow_flip: return
                bad=True
            done=done+(x,)
        else:
            d[c]=e,u^v^z,x+y
            d[e]=c,u^v^z,x+y
    t=old.copy()
    t[F]=(H//4,p)
    t[H]=(F//4,inverse[p])
    return (n,t,d,done),bad
def options(state,F,target=None,initial=False):
    n,table,bd,done=state
    if target is None:
        # Fix a transposition for first discovery of any new tetrahedron.
        q=(2,1,0,3)
        yield connect(state,F,4*n+q[F%4],q,initial)
    for H in range(4*n) if target is None else (target,):
        if H!=F and H not in table:
            for p in maps[F%4,H%4]:
                pair=connect(state,F,H,p,initial)
                if pair: yield pair
def trails(bd):
    return [(s,r,x) for s,(r,_,x) in bd.items() if s<r]
def central_edge(st):
    return next(x for x in st[3] if 1 in x)
# For each possible image of tetrahedron 0 propagate an actual isomorphism.
# Only merge when the distinguished edge maps to its counterpart.
def equiv(a,b):
    if a[0]!=b[0] or len(a[1])!=len(b[1]): return False
    for k in central_edge(b):
        for q in P:
            if {q[0],q[1]}!={k//4%4,k%4}: continue
            lab={0:(k//16,q)}
            todo=[0]
            ok=True
            while todo and ok:
                i=todo.pop()
                j,w=lab[i]
                for f in vertices:
                    x=a[1].get(4*i+f)
                    y=b[1].get(4*j+w[f])
                    if x is None or y is None:
                        if x!=y: ok=False; break
                        continue
                    u,p=x
                    v,r=y
                    m=v,tuple(r[w[h]] for h in inverse[p])
                    if u not in lab:
                        lab[u]=m
                        todo.append(u)
                    elif lab[u]!=m:
                        ok=False; break
            if ok and len(lab)==a[0] and len({j for j,_ in lab.values()})==b[0]:
                return True
    return False
stars=[]
def begin(st,flipped=False):
    # Start on the side 23. Track other reversals separately to count raw stars.
    items=[s for s in trails(st[2]) if 1 in s[2]]
    if items:
        u,v,x=items[0]
        if len(x)>5: return
        for h,bad in options(st,u//4,v//4 if len(x)==5 else None,True):
            begin(h,flipped or bad)
    elif len(central_edge(st))==5:
        if flipped: stats['flipped stars']+=1; return
        stats['stars']+=1
        if not any(equiv(st,b) for b in stars): stars.append(st)
# Certified support from one ideal shape per triple. Triangle (0,1,z)
# has sides exp(w0),exp(w1),exp(w2) opposite 0,1,z, up to scale.
def bw(z):
    return z.polylog(2).imag+abs(z).log()*(1-z).arg()
def lob(t):
    return acb(0,t*2).exp().polylog(2).imag/2
unit=arb.pi()/3
regular=3*lob(unit)
assert regular.overlaps(bw(acb(arb(1)/2,arb(3).sqrt()/2)))
scale=2**20
@cache
def price(a,b):
    if b==0: return arb(0)
    u,v=arb(a)/scale,arb(b)/scale
    # sides 1, exp(u), exp(v), normalise by exp(v)
    l=(-2*v).exp()
    m=(2*(u-v)).exp()
    h=(1+m-l)/2
    square=m-h*h
    if not square>0: raise ArithmeticError("unusable multiplier")
    z=acb(h,square.sqrt())
    beta=-(1-z).arg()
    gamma=arb.pi()-z.arg()-beta
    assert z.arg()>0 and beta>0 and gamma>0
    volume=lob(z.arg())+lob(beta)+lob(gamma)
    assert volume.overlaps(bw(z))
    return volume-regular+u*(beta-unit)+v*(gamma-unit)
def cost(w):
    a,b,c=sorted(w)
    return price(b-a,c-a)
@cache
def outer(y):
    high=arb(0)
    for h in combinations_with_replacement(range(3),3):
        if sum(h):
            high=high.max(cost([y*i for i in h])/sum(h))
    return high
@cache
def index(x):
    f,g=x//4%4,x%4
    assert f<g
    return 3*(x//16)+(g-1 if f==0 else next(v-1 for v in (1,2,3) if v not in (f,g)))
weak=arb(1)
def check(n,columns,Y):
    global weak
    assert len(columns)==len(Y) and len(columns[0])==5 and len(columns[1])<=7
    assert all(len(x)==6 for x in columns[2:])
    assert len(set().union(*columns))==sum(map(len,columns))
    val=unit*(Y[0]-Y[1])/scale
    weights=[0]*(3*n)
    for y,x in zip(Y,columns):
        for k in x: weights[index(k)]+=y
    for i in range(0,len(weights),3): val-=cost(weights[i:i+3])
    r=7-len(columns[1])
    if r: val-=r*outer(Y[1])
    if val>limit:
        stats['certified']+=1
        weak=weak.min(val)
        return True
    return False
# The multiplier and face proposals below have zero authority to prune.
# Use finite differences of the full angle-residual vector in batches.
def suggest(n,columns):
    d=len(columns)
    r=7-len(columns[1])
    A=np.zeros((3*n+3,d))
    for j,x in enumerate(columns):
        for k in x: A[index(k),j]+=1
    A[-1,1]=2
    rhs=np.zeros(d)
    rhs[:2]=[pi/3,-pi/3]
    W=A.copy()
    W[-1,1]=r
    y=np.zeros(d)
    diff=np.vstack([np.zeros(d),np.eye(d)*1.e-6])
    # Opposite angles by scalar products.
    for k in range(10):
        a,b,c=np.exp(((diff+y)@A.T).reshape(d+1,n+1,3)).transpose(2,0,1)
        cs=np.stack(((b*b+c*c-a*a)/(2*b*c),(c*c+a*a-b*b)/(2*c*a),(a*a+b*b-c*c)/(2*a*b)),axis=2)
        D=np.arccos(np.clip(cs,-1,1)).reshape(d+1,-1)-pi/3
        residual=D@W-rhs
        if np.max(abs(residual[0]))<2.e-9: break
        jac=(residual[1:]-residual[0]).T*1.e6
        step=np.linalg.lstsq(jac+1.e-7*np.eye(d),-residual[0],rcond=1.e-11)[0]
        y+=step/max(1,np.max(abs(step))*8)
        if np.max(abs(y))>.36: break
    for mesh in (2048,scale):
        if check(n,columns,[int(i)*(scale//mesh) for i in np.rint(y*mesh)]): return None
    return D[0]
def support(n,cols):
    try: return suggest(n,cols)
    except ArithmeticError:
        stats['declined']+=1
        return np.ones(3*n)
def strip(paths):
    ones=[(u//4,v//4) for u,v,x in paths if len(x)==1]
    if len(ones)!=1: return False
    a,b=ones[0]
    return a!=b and sorted(len(x) for u,v,x in paths if u//4==a and v//4==b)==[1,3,5]
def fill(st):
    n,t,d,loops=st
    stats['fill']+=1
    stats['largest']=max(stats['largest'],n)
    assert n<=48
    if sorted(map(len,loops))!=[5]+[6]*(len(loops)-2)+[7]: return
    paths=trails(d)
    if any(len(x)>6 for u,v,x in paths): return
    tight=[(u//4,v//4) for u,v,x in paths if len(x)==6]
    if tight:
        stats['forced']+=1
        for a,_ in options(st,*tight[-1]): fill(a)
        return
    if strip(paths):
        stats['descent']+=1
        return
    cols=sorted(loops,key=lambda x:{5:0,7:1,6:2}[len(x)])
    if not d: stats['closed']+=1
    dev=support(n,cols)
    if dev is None: return
    if not d:
        stats['leaves']+=1
        assert len(t)==4*n and len(loops)==n
        print('leaf',*[str(t[i][0])+'/' + ''.join(map(str,t[i][1])) for i in range(4*n)],flush=True)
        return
    score=Counter()
    for u,v,x in paths:
        wt=(2.25**len(x))*abs(sum(dev[index(k)] for k in x))
        score[u//4]+=wt
        score[v//4]+=wt
    F=max(score,key=score.get)
    stats['splits']+=1
    for a,_ in options(st,F): fill(a)
def grow(st,initial,marks):
    # Follow only the trail of ONE seed mark. Other marks may be picked
    # up passively. New occurrences are not pre-labelled.
    stats['growth']+=1
    n,t,d,loops=st
    paths=trails(d)
    if any(len(x)>7 for _,_,x in paths): return
    if any(len(x)!=6 for x in loops if 1 not in x and marks.isdisjoint(x)): return
    if any(len(x)>6 and marks.isdisjoint(x) for _,_,x in paths): return
    seed=min(marks)
    used=set(marks)
    for x in loops:
        if not marks.isdisjoint(x):
            if len(x)!=7 or not marks.issubset(x) or any(i<initial and i not in marks for i in x): return
            stats['roots']+=1
            fill(st)
            return
    for u,v,x in paths:
        if not marks.isdisjoint(x):
            if any(i<initial and i not in marks for i in x): return
            used.update(x)
        if seed in x: F,H=v//4,(u//4 if len(x)==7 else None)
    if len(used)>7: return
    for a,_ in options(st,F,H): grow(a,initial,marks)
def launch(st):
    n,t,d,loops=st
    paths=trails(d)
    if any(len(x) not in (6,7) for x in loops if 1 not in x): return
    five=central_edge(st)
    six=[x for x in loops if len(x)==6]
    must=[x for x in loops if len(x)==7]
    if len(must)>1: return
    optional=[]
    for u,v,x in paths:
        if len(x)>7: return
        if len(x)==7 or (len(x)==6 and u//4==v//4): must.append(x)
        else: optional.append(x)
    def choose(k,bag):
        if len(bag)>7: return
        if k==len(optional):
            stats['markings']+=1
            if support(n,[five,bag]+six) is None:
                stats['early']+=1
                return
            assert bag, ('disjoint case needs more work',st)
            grow(st,16*n,set(bag))
        else:
            choose(k+1,bag)
            choose(k+1,bag+optional[k])
    choose(0,sum(must,()))
if __name__=='__main__':
    begin((1,{},single(0),()))
    print(sys.argv[1],limit,stats,'inequivalent',len(stars),flush=True)
    for i,st in enumerate(stars):
        launch(st)
        print(i+1,stats,flush=True)
    assert stats['closed']>=stats['leaves']>0
    assert stats['certified']>0 and weak>limit
    print('COMPLETE' ,weak,'min lower bound',price.cache_info())
