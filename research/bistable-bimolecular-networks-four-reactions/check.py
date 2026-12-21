"""Independent verifier, Python standard library only. No generator imports.
Usage: python3 check.py [cases.txt rates.txt]
"""
from collections import Counter
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
import sys

# Third coordinate is padding to total two.
point = dict(A=(2,0,0), B=(0,2,0), **{'0':(0,0,2)},
             M=(1,1,0), X=(1,0,1), Y=(0,1,1))
rename = str.maketrans('XYAB','YXBA')
source = '0XYAMB'
edge = {a+b for a in point for b in point if a!=b}
vec = {e: tuple(t-s for t,s in zip(point[e[1]],point[e[0]])) for e in edge}
order = {k:i for i,k in enumerate(source)}
orange = {
    '2X'+l:'X0YAMB'+l for l in ['B0','BX']
} | {
    '2A'+l:'A0YAMB'+l for l in ['B0','BX','BA']
} | {
    '3X'+l:'X0YAAB'+l for l in ['B0','BX','M0','MX','MY']
}


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def split(code):
    need(len(code)==8, 'bad length '+code)
    parts=tuple(code[i:i+2] for i in range(0,8,2))
    need(set(parts)<=edge and len(set(parts))==4,'bad arrows '+code)
    return parts


def cross(u,v):
    return u[0]*v[1]-u[1]*v[0]


def signature(net):
    def key(e):
        x,y,_=vec[e]
        g=gcd(x,y)
        return e[0],x//g,y//g
    return min(tuple(sorted(key(e) for e in n)) for n in
               (net,tuple(e.translate(rename) for e in net)))


def eligible(n):
    """Necessary tests for the chosen orientation, directly in vector coordinates."""
    if any(e[0]=='0' for e in n): return False
    by_src={e[0]:vec[e][:2] for e in n}
    if len(by_src)!=4 or 'Y' not in by_src: return False
    b,d = by_src['Y']
    if b<=0 or d>0: return False
    if 'X' not in by_src:
        # H coefficients multiplied by b.
        def H(s):
            u,v=by_src[s]
            return b*v-d*u
        return H('A')<0 and H('M')>0 and H('B')<0
    a,c=by_src['X']
    if a>=0 or a*d<=b*c: return False
    need((a,c,d)==(-1,0,-1) and b in (1,2), 'linear directions')
    Q=[(point[s][1], u+b*v, u+v) for s,(u,v) in by_src.items() if s not in 'XY']
    # W-increasing arrow, dissipative arrow, in increasing order of y-degree.
    for (i,h,t),(j,k,l) in permutations(Q):
        if h>0:
            need(t==0,'increasing direction has total loss')
            if l<0 and i<j: return True
    return False


def support(net):
    names={e[0] for e in net}
    if len(names)<4: return 'R'
    # Check homogeneous normal forms by reading exponents.
    E={point[s]:s for s in names}
    for i,j,k in permutations(range(3)):
        def at(u,v,w):
            arg=[0,0,0]
            arg[i],arg[j],arg[k]=u,v,w
            return E.get(tuple(arg))
        A,B,Z=at(2,0,0),at(0,2,0),at(0,0,2)
        M,X,Y=at(1,1,0),at(1,0,1),at(0,1,1)
        if A and M and B: return 'L'
        if Z and X and Y and M: return 'P'
        if A and X and B and Y:
            # Check cubic obstruction directly for unit rates. Each product
            # below acquires the same factor (all four rates) at general rates.
            def column(s):
                v=next(vec[e] for e in net if e[0]==s)
                return v[i],v[j]
            a,b,c,d=column(X),column(Y),column(A),column(B)
            coeff=cross(a,c),-cross(b,c),cross(a,d),-cross(b,d)
            if all(v>0 for v in coeff) or all(v<0 for v in coeff):
                h,l,r,s=coeff
                need(l*r<=h*s,'cubic obstruction failed '+str(net))
            return 'C'
    raise ValueError('unknown support '+str(net))


def witness(data):
    seen={}
    for line in data.splitlines():
        key,code,*entries=line.split()
        need(key in orange and key not in seen and code==orange[key], 'wrong orange entry '+key)
        rates=list(map(int,entries))
        need(len(rates)==4 and min(rates)>0, 'bad rates '+key)
        net=split(code)
        # F(1,1), Jacobian columns at (1,1) and at (0,0).
        val=[0,0]
        jac=[[0,0],[0,0]]
        lin=[[0,0],[0,0]]
        for e,t in zip(net,rates):
            for j in range(2):
                a=t*vec[e][j]
                val[j]+=a
                for i in range(2):
                    z=point[e[0]][i]*a
                    jac[i][j]+=z
                    if point[e[0]][2]==1: lin[i][j]+=z
        need(val==[0,0], 'not an equilibrium '+key)
        def hurwitz(J):
            return cross(*J)>0 and J[0][0]+J[1][1]<0
        need(hurwitz(jac),'unstable witness '+key)
        if key[1]=='A':
            need(lin[0]==[0,0] and lin[1][0]+3*lin[1][1]<0 and net[0]=='A0',
                 'singular Lyapunov test '+key)
        else:
            need(hurwitz(lin),'unstable origin '+key)
        seen[key]=signature(net)
    need(seen.keys()==orange.keys() and len(set(seen.values()))==len(orange),'orange coverage')
    return {sig:key for key,sig in seen.items()}


def verify(case_text,rate_text):
    lookup=witness(rate_text)
    # Construct the universe independently, without referring to file order.
    rest={frozenset(net) for net in combinations(sorted(edge),4)}
    counts=Counter()
    for line in case_text.splitlines():
        code,r,tag,label=line.split()
        net=split(code)
        need(list(net)==sorted(net,key=lambda e:(order[e[0]],order[e[1]])), 'order '+code)
        need(frozenset(net) in rest,'duplicate '+code)
        rest.remove(frozenset(net))
        full=any(cross(vec[a],vec[b]) for a,b in combinations(net,2))
        need(r==('2' if full else '1'),'rank '+code)
        need(tag==support(net),'support '+code)
        survive=full and (eligible(net) or eligible([e.translate(rename) for e in net]))
        need(survive==(label!='-'),'exclusion '+code)
        if survive:
            need(lookup.get(signature(net))==label,'equivalence '+code)
            counts[label]+=1
        else:
            need(signature(net) not in lookup,'missed ray variant '+code)
        counts['rank'+r]+=1
        counts[tag]+=1
    need(not rest,'missing networks')
    need(counts['rank1']+counts['rank2']==27405,'universe size')
    need(all(counts[k] for k in orange),'missing class')
    return dict(sorted(counts.items()))


def main():
    paths=sys.argv[1:] or ['cases.txt','rates.txt']
    need(len(paths)==2, 'expected two input files')
    counts=verify(*(Path(p).read_text() for p in paths))
    print('Verified',counts)
    print('Labelled survivors',sum(counts[k] for k in orange),'classes',len(orange))


if __name__=='__main__': main()
