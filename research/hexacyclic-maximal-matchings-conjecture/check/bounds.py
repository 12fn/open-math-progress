#!/usr/bin/env python3
"""Independent verifier for the finite lemmas in proof.md. Standard library only."""
from itertools import product
from pathlib import Path
from functools import lru_cache
import sys

def require(condition,message):
    if not condition:
        raise ValueError(message)

# M means saturated by an incoming edge or the rung, U exposed, R matched forward.
states = [''.join(s) for s in product('MUR', repeat=2) if s!=('U','U')]
N = range(len(states))

def enumerate_tile(top):
    """Try the five edge bits of one tile for each pair of boundary conditions.
    Vertices 0,1 are on the left. 2,3 are on the right. 4,5 are private."""
    E = [(2,3)]
    for s,path in enumerate(([0]+list(range(4,3+top))+[2],
                             [1]+list(range(3+top,6))+[3])):
        E.extend(zip(path,path[1:]))
    require(len(E)==5,'bad tile')
    table = [[0]*8 for _ in N]
    for bits in product((0,1),repeat=5):
        deg = [0]*6
        for bit,(u,v) in zip(bits,E):
            deg[u]+=bit
            deg[v]+=bit
        if max(deg)>1:
            continue
        for i,l in enumerate(states):
            if any(deg[s]!=(l[s]=='R') for s in (0,1)):
                continue
            for j,r in enumerate(states):
                if any(deg[s+2]!=(r[s]=='M') for s in (0,1)):
                    continue
                exposed = [c=='U' for c in l+r] + [d==0 for d in deg[4:]]
                if all(not (exposed[u] and exposed[v]) for u,v in E):
                    table[i][j]+=1
    return table

def multiply(a,b):
    cols=list(zip(*b))
    return [[sum(map(int.__mul__,r,c)) for c in cols] for r in a]

def matrices(root):
    m={c:enumerate_tile(t) for c,t in zip('ABC',(2,1,3))}
    P=[[int(a==b[::-1]) for b in states] for a in states]
    m['P']=P
    rows=[list(map(int,r.split())) for r in (root/'matrices.txt').read_text().splitlines()]
    require([r for c in 'ABCP' for r in m[c]]==rows,'wrong matrix entry')
    m['D']=multiply(m['B'],P)
    require(multiply(P,m['D'])==m['C'] and multiply(P,m['A'])==multiply(m['A'],P),
            'swap relations')
    require(all(any(row) for mat in m.values() for row in mat),'zero row')
    return m

def words(pattern):
    # * means arbitrary, + angular, ? either B or D
    classes={'*':'ABC','+':'BC','?':'BD'}
    return (''.join(s) for s in product(*(classes.get(t,t) for t in pattern)))

def compare(root,M):
    rules=[
        ('***', 'AA', 'BB', '***'),
        ('***', 'AA', 'BC', '****'),
        ('**A', 'A',  'B',  'A**'),
        ('****','ABA','BBB','****'),
        ('**++','AB', 'BB', '+****'),
        ('????','DD', 'BB', '?????'),
        ('???B','D',  'B',  'B????')]
    lines=[]
    for left,p,q,right in rules:
        low=None
        size=0
        for u in words(left):
            hi,lo=M(u+p),M(u+q)
            for v in words(right):
                # Compare both products directly, at every entry.
                big,small=multiply(hi,M(v)),multiply(lo,M(v))
                diff=min(big[i][j]-small[i][j] for i in N for j in N)
                require(diff>0, f'failed {u} ({p},{q}) {v}')
                if low is None or low>diff:
                    low,L,R=diff,u,v
                size+=1
        lines.append(f'{p} {q} {size} {low} {L} {R}')
    require(lines==(root/'local.txt').read_text().splitlines(),'incorrect local certificate')
    print('Local comparisons (larger, smaller, pairs, margin, first minimizing flanks)')
    print(*lines,sep='\n')

def small(root,M):
    lines=[]
    for h in range(5,11):
        groups={}
        for word in words('*'*h):
            # Meet in the middle, taking a Frobenius product with a transpose.
            x=M(word[:h//2])
            y=M(word[h//2:])
            t=sum(x[i][j]*y[j][i] for i in N for j in N)
            groups.setdefault(t,[]).append(word)
        keys=sorted(groups)
        for value in keys[:2]+keys[-2:]:
            lines.append(f'{h} {value} '+ ' '.join(groups[value]))
        expected={'B'*h,'C'*h}
        if h==5:
            expected={s[k:]+s[:k] for s in ('BBBCC','CCCBB') for k in range(h)}
        require(set(groups[keys[0]])==expected,'wrong minimizers')
        require(groups[keys[-1]]==['A'*h],'wrong maximizers')
        def orbit(rep):
            return {r[k:]+r[:k] for r in (rep,rep.translate(str.maketrans('BC','CB')))
                    for k in range(h)}
        next_min = 'ABBBB' if h==5 else 'BBB'+'C'*(h-3) if h in (6,8) else 'B'*(h-1)+'C'
        require(set(groups[keys[1]])==orbit(next_min),'wrong second minimizers')
        require(set(groups[keys[-2]])==orbit('A'*(h-1)+'B'),'wrong second maximizers')
        print(h, 'minimum', keys[0], 'maximum', keys[-1], 'words',sum(map(len,groups.values())))
    require(lines==(root/'short.txt').read_text().splitlines(),'incorrect short certificate')

def runners(root,M):
    # The first four claims are ordinary entrywise comparisons.
    lines=[]
    for s,t,border in [('AB','BB','AAA'), ('AB','BC','AAA'),
                       ('ABA','BBC','BBB'), ('A','C','BBBBB')]:
        a=M(border+s+border)
        b=M(border+t+border)
        lines.append((s+'-'+t,min(a[i][j]-b[i][j] for i in N for j in N)))
    # Each possible separator between D's is a short B-run or a
    # nonnegative combination of padded matrix units.
    def trdiff(x,y):
        return sum(x[i][i]-y[i][i] for i in N)
    short=min(trdiff(M('D'+'B'*p+'D'+'B'*q), M('DD'+'B'*(p+q)))
              for p in range(1,16) for q in range(1,16) if p+q>=9)
    lines.append(('short-short',short))
    # For one long gap, use cyclicity and read the coefficient of each
    # matrix unit in that gap from the entry with transposed indices.
    pad='B'*8
    mid=min(M(pad+'D'+'B'*p+'D'+pad)[j][i]-M(pad+'DD'+'B'*p+pad)[j][i]
            for i in N for j in N for p in range(1,16))
    lines.append(('short-long',mid))
    # For two long gaps compute the trace differences using the
    # rank-one factorizations of the two units: tr(U Eij V Ekl) = Uli Vjk.
    one=M(pad+'D'+pad)
    two=M(pad+'DD'+pad)
    zero=M(pad+pad)
    both=min(one[l][i]*one[j][k]-two[l][i]*zero[j][k]
             for i,j,k,l in product(N, repeat=4))
    lines.append(('long-long',both))
    require(all(n>0 for _,n in lines),'runner comparison failed')
    require([f'{name} {n}' for name,n in lines]==(root/'runner.txt').read_text().splitlines(),
            'incorrect runner certificate')
    print('Second-value margins',dict(lines))

def main(root):
    m=matrices(root)
    @lru_cache(None)
    def M(w):
        return m[w] if len(w)==1 else multiply(m[w[0]],M(w[1:]))
    compare(root,M)
    small(root,M)
    runners(root,M)

if __name__=='__main__':
    main(Path(sys.argv[1] if len(sys.argv)>1 else 'certificates'))
