"""The ten-letter check (Lemma 3) and the finite facts (F1) to (F5) behind both constructions, from blocks.txt.

Section 4 of the paper explains the test for all subsets (function independent). Python 3.10 or later, no packages.
A failed test raises an error. Nothing depends on assert statements."""
from itertools import product
from pathlib import Path

def require(test, *context):
    if not test:
        raise ValueError(context)

def raw(t, strict=False):
    # Starts of matching comparisons are set bits, in reverse order.
    x, n = int(t, 2), len(t)
    for p in range(1, (3*n)//7+1):
        m = (4*p+2)//3 if strict else (4*p)//3 + 1
        if p+m > n:
            break
        a = ((1 << (n-p))-1) & ~(x ^ (x >> p))
        while a and m > 1:
            a &= a >> (m//2)
            m -= m//2
        if a:
            return False
    return True

def closed():
    words = [s for j in range(1024) if raw(s := format(j,'010b'), True)]
    require(len(words)==48)
    overlaps=[s for s in words if any(s[i:i+p+1]==s[i+p:i+2*p+1]
              for p in range(1,5) for i in range(10-2*p))]
    require(overlaps==['0011001101','0100110011','1011001100','1100110010'])
    for s in words:
        for a in '01':
            require(not raw(s[:5]+a+s[5:], True), s, a)
    require(raw('00101100',True) and raw('001001100',True))
    print('strict 48 words, 96 central attempts, 0 successes, distance 4 attained')

def expand(s, table):
    return ''.join(table[int(c)] for c in s)

def base(s):
    return ''.join(str(i%2)*(1+(c=='2')) for i,c in enumerate(s))

def singles(s):
    w = base(s)
    require(raw(w),w)
    i = 0
    last = -1
    for c in s:
        if c=='3':
            require(i > last)
            last = i+1
            require(raw(w[:i]+w[i]+w[i:]), w, i)
        i += 1+(c=='2')

def independent(s):
    # For each d, find candidate starts by requiring compatibility
    # of the d-1 pairs of internal runs. Then maximize 3L-7p.
    n = len(s)
    one,two = [int(''.join('1' if c==a else '0' for c in s[::-1]),2)
               for a in '12']
    for d in range(2, n//2+1, 2):
        conflict = (one & (two>>d)) | (two & (one>>d))
        i = 0
        while i+2*d < n:
            bad = (conflict >> (i+1)) & ((1<<(d-1))-1)
            if bad:
                i += bad.bit_length()
                continue
            # For a fixed left end, grow a window with up to 3d+1 runs.
            # End runs are limited only by the available length.
            for m in range(2*d+1,min(3*d+1,n-i)+1):
                if 3*(2*(m-2*d)) <= d:
                    continue
                score = 0
                for j in range(d):
                    choices = []
                    for b in (1,2):
                        value = -7*b
                        for k in range(j,m,d):
                            x = s[i+k]
                            if k==0 or k==m-1:
                                value += 3*min(b,1 if x=='1' else 2)
                            elif x=='3' or int(x)==b:
                                value += 3*b
                            else:
                                break
                        else:
                            choices.append(value)
                    if not choices:
                        break
                    score += max(choices)
                else:
                    require(score<=0,s,i,d,m,score)
            i += 1

def factors(F,k):
    t = '0'
    R = set()
    while len(t)<k:
        t = expand(t,F)
    queue = [t]
    for s in queue:
        u=expand(s,F)
        for z in (s,u):
            for j in range(len(z)-k+1):
                v=z[j:j+k]
                if v not in R:
                    R.add(v)
                    queue.append(v)
    return sorted(R)

def check(ind, B):
    F,k,r,M = (['012','02','1'],9,14,48) if ind else (['001','00111'],18,39,120)
    expected = [(72,7),(26,3),(72,7)] if ind else [(43,6),(75,10)]
    require([(len(base(t)),t.count('3')) for t in B]==expected)
    require(all(set(t)<={'1','2','3'} and '33' not in t and t[0]!='3' and t[-1]!='3'
                and len(t)%2 == (not ind or j!=1) for j,t in enumerate(B)))
    R=factors(F,k)
    labels={}
    low=10**6
    for s in R:
        if not ind:
            require(all(s[:d]!=s[d:2*d] for d in (2,4,6,8)))
        t=expand(s,B)
        n=len(base(expand(s[1:-1],B)))
        low=min(low,n)
        require(n>7*M)
        annotations=[(int(a)%2, j) for a in s for j in range(len(B[int(a)]))]
        for i in range(len(t)-2*r):
            u=t[i:i+2*r+1]
            require(len(base(u))+(u.count('3') if ind else 1)<=M)
            label=annotations[i+r]
            require(labels.setdefault(u,label)==label)
        (independent if ind else singles)(t)
    require(2*r+1 < min(len(t) for t in map(lambda s:expand(s[1:-1],B),R)))
    words=list(labels)
    for j,x in enumerate(words):
        for y in words[:j]:
            if labels[x]==labels[y]:
                continue
            if ind:
                require(any(a+b in ('12','21') for a,b in zip(x,y)))
            else:
                require(sum((a=='2')!=(b=='2') for a,b in zip(x,y))>=2)
    require((len(R),low,len(labels))==((28,366,129) if ind else (29,880,138)))
    print('independent' if ind else 'single',len(R),'sources, shortest interior',low,
          'different contexts',len(labels))

if __name__=='__main__':
    closed()
    T=Path('blocks.txt').read_text().split()
    check(True,T[:3])
    check(False,T[3:])
