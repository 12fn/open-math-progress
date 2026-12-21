"""Pure Python exact verifier. No imports from search. See proof.md."""
from pathlib import Path
import sys

def orbit(i,w):
    s = format(i, f'0{w}b')
    for t in (s,s[::-1]):
        for j in range(w):
            yield int(t[j:]+t[:j],2)

def multiplicity(i,w):
    # Cyclic runs of 1s, split at any zero.
    if i==(1<<w)-1:
        return 2
    s = format(i, f'0{w}b')
    p = s.index('0')
    g = 1
    for run in (s[p+1:]+s[:p]).split('0'):
        g *= 1+2*len(run)
    return g

def disjoint(x,w):
    # Product over all bits of [[1,1],[1,0]].
    for k in reversed(range(w)):
        d = 1<<k
        for i in range(0,len(x),2*d):
            for j in range(i,i+d):
                a = x[j]
                x[j] = a+x[j+d]
                x[j+d] = a

def verify(w,root):
    files = sorted(root.glob(f'w{w}-*.txt'))
    if not files or any(p.name!=f'w{w}-{k}.txt' for k,p in enumerate(files)):
        raise ValueError("chunk order")
    vec = [int(t) for p in files for t in p.read_text().splitlines()]
    if not vec or min(vec)<=0:
        raise ValueError("not a positive test vector")
    x = [None]*(1<<w)
    reps = []
    for i in range(len(x)):
        if x[i] is not None:
            continue
        reps.append(i)
        v = vec[len(reps)-1]*multiplicity(i,w)
        for j in orbit(i,w):
            x[j] = v
    if len(reps)!={22:96909,24:352698}[w] or len(reps)!=len(vec) or None in x:
        raise ValueError("bad vector length")
    print(w, len(reps), "representatives. Applying three disjointness transforms", flush=True)
    for _ in range(3):
        disjoint(x,w)
    # Test exact ratios at the representatives. All other checks follow by symmetry.
    low,high = x[0]*S//vec[0],x[0]*S//vec[0]+1
    for i,u in zip(reps,vec):
        z = x[i]*S//u
        low = min(low,z)
        high = max(high,z+1)
    print(f'{low}/{S} <= rho({w}) < {high}/{S}',flush=True)
    return low,high

S = 10**20
D = 10**30
def check(root):
    a,b,c,l,u = map(int,(root/'bounds.txt').read_text().splitlines())
    if not (0<a and 0<b<c and 0<l<u and a*l**8<b*D**8 and c*D**96<S*u**96):
        raise ValueError('invalid endpoint inequalities')
    if (l,u)!=(1549560101335769447091537724760,1549560101335769447091538174606):
        raise ValueError('claim changed')
    if u-l!=449846 or l//10**7!=u//10**7:
        raise ValueError('width or common prefix')
    if not (1549560101248*D < l*10**12 and u*10**12 < 1549560101400*D):
        raise ValueError('comparison with old endpoints')
    l22,u22 = verify(22,root)
    if u22!=a or l22!=5474461953031890405055583220621575566:
        raise ValueError('width-22 quotient mismatch')
    if verify(24,root)!=(b,c):
        raise ValueError('width-24 quotient mismatch')
    print(f'OK {l}/{D} < eta < {u}/{D}')

if __name__=="__main__":
    check(Path(sys.argv[1]) if len(sys.argv)>1 else Path('cert'))
