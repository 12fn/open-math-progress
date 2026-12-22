"""Referee's own checker: definition only (delete coordinates, compare descendant sets)."""
import os,re,sys
from fractions import Fraction
from math import ceil,floor
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','cert')
def desc(w,t):
    s={tuple(w)}
    for _ in range(t): s={u[:i]+u[i+1:] for u in s for i in range(len(u))}
    return s
def perfect(n,q,words):
    seen={}
    if len(set(words))!=len(words): return 'dup word'
    for w in words:
        if len(w)!=n or not all(0<=x<q for x in w): return 'bad word'
        for d in desc(w,n-2):
            if d in seen: return f'collision {d} {w} {seen[d]}'
            seen[d]=w
    return True if len(seen)==q*q else f'missing {q*q-len(seen)}'
def L(n,q): return ceil(Fraction(q,n)*ceil(Fraction(2*q,n-1)))
def U(n,q): return q+floor(Fraction(q,n)*floor(Fraction(2*(q-1),n-1)))
have={}
for f in sorted(os.listdir(R)):
    m=re.fullmatch(r'(\d)-(\d+)-(\d+)',f)
    if not m: continue
    n,q,k=map(int,m.groups())
    W=[tuple(map(int,l.split())) for l in open(os.path.join(R,f))]
    r=perfect(n,q,W); ok=(r is True and len(W)==k)
    print(f,ok,r,'L,U=',L(n,q),U(n,q)); have.setdefault((n,q),[]).append(k)
    if not ok: sys.exit('FAIL')
print({k:sorted(v) for k,v in have.items()})
A=lambda q:L(5,q)+(q%10 in(4,6)); B=lambda q:U(5,q)-(q%10 in(7,9))
print('q,L,U,A,B',[(q,L(5,q),U(5,q),A(q),B(q)) for q in range(1,11)])
