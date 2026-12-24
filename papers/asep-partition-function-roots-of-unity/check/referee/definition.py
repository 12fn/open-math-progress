# Weights by listing all tableaux (Definitions 3.7, 3.8 of arXiv:1510.05023), random rational rates.
# Tests that they are stationary weights of the Markov chain, the five relations (3) of the paper, the mirror symmetry, and
# the recurrence of Lemma 3. The identity with Th is not used in the paper.
# Written by the AI referee of the notes behind the paper; only labels and comments were adapted.
import itertools, random, sys
from fractions import Fraction as F
from functools import lru_cache
random.seed(20261222)
def weights_by_tableaux(tau, al, be, ga, de, q):
    """tau: string over D,E,A (tau_1 first). Literal enumeration of fillings, column by column, tiles bottom to top, u=1."""
    # strips: list, bottom strip = most recent; entry = closest label to the right
    tot=0
    def column(strips, tcount, isA, start):
        # yields (weight,newstrips)
        tiles=[('sq' if not isA else 'tall',m) for m in range(len(strips)-1,-1,-1)]
        if not isA: tiles=[('corner',None)]+tiles+[('short',None)]*tcount
        out=[]
        def rec(k,below,w,st,corner):
            if k==len(tiles): out.append((w,st if corner is None else st+[corner])); return
            kind,m=tiles[k]
            blocked = below in ('a','g')
            if kind=='corner':
                for x,wx in start: rec(k+1,x,w*wx,st,x)
                return
            if kind=='sq':
                right=st[m]
                # empty
                if right=='b': e=1
                elif right=='d': e=q
                else: e = 1 if below in('a','d') else q
                rec(k+1,below,w*e,st,corner)
                if right not in('b','d') and not blocked:
                    for x,wx in(('a',al),('b',be),('g',ga),('d',de)):
                        s2=list(st); s2[m]=x; rec(k+1,x,w*wx,s2,corner)
            elif kind=='tall':
                right=st[m]
                e={'b':1,'d':q*q,'a':q,'g':q}[right]
                rec(k+1,below,w*e,st,corner)
                if right in('a','g'):
                    for x,wx in(('b',be),('d',de*q)):
                        s2=list(st); s2[m]=x; rec(k+1,below,w*wx,s2,corner)
            else: # short rhombus
                e={'a':1,'g':q*q,'b':q,'d':q}[below]
                rec(k+1,below,w*e,st,corner)
                if not blocked:
                    rec(k+1,'a',w*al,st,corner); rec(k+1,'g',w*ga*q,st,corner)
        rec(0,None,1,list(strips),None)
        return out
    def go(j,strips,tc,w):
        nonlocal tot
        if j==len(tau): tot+=w; return
        L=tau[j]
        start={'D':(('a',al),('d',de)),'E':(('b',be),('g',ga)),'A':()}[L]
        for w1,s1 in column(strips,tc,L=='A',start): go(j+1,s1,tc+(L=='A'),w*w1)
    go(0,[],0,1); return tot
class P:  # weights through the relations, for words of moderate size, generic rates
    def __init__(s,al,be,ga,de,q): s.v=(al,be,ga,de,q); s.m={}
    def __call__(s,w):
        if w in s.m: return s.m[w]
        r=weights_by_tableaux(w,*s.v); s.m[w]=r; return r
def words(n,r):
    for pos in itertools.combinations(range(n+r),r):
        for c in itertools.product('DE',repeat=n):
            c=iter(c); yield ''.join('A' if i in pos else next(c) for i in range(n+r))
if __name__=='__main__':
    for trial in range(2):
        v=[F(random.randint(1,40),random.randint(41,60)) for _ in range(5)]
        al,be,ga,de,q=v; p=P(*v); lam=lambda M: al*be-ga*de*q**(M-1)
        sizes=[(n,r) for n in range(0,5) for r in range(0,4) if n+r<=5 and n+2*r<=7 and n<=4]
        cnt=0
        for n,r in sizes:
            for w in words(n,r):
                # stationarity
                b=F(0); N=len(w)
                sw=lambda i:w[:i]+w[i+1]+w[i]+w[i+2:]
                order={'E':0,'A':1,'D':2}
                for i in range(N-1):
                    x,y=order[w[i]],order[w[i+1]]
                    if x>y: b+= -p(w)+q*p(sw(i))
                    if x<y: b+= p(sw(i))-q*p(w)
                if N:
                    if w[0]=='E': b+= -al*p(w)+ga*p('D'+w[1:])
                    if w[0]=='D': b+= al*p('E'+w[1:])-ga*p(w)
                    if w[-1]=='D': b+= -be*p(w)+de*p(w[:-1]+'E')
                    if w[-1]=='E': b+= be*p(w[:-1]+'D')-de*p(w)
                assert b==0,(w,b)
                M=n+2*r
                for i in range(N-1):
                    X,Y=w[:i],w[i+2:]; c=w[i:i+2]
                    if c=='DE':
                        assert p(w)==q*p(X+'ED'+Y)+lam(M)*(p(X+'D'+Y)+p(X+'E'+Y))
                        Th=lambda i:(al*be-q**(2*i)*ga*de)**2-q**i*(al*(1-q-be+de)+q**i*de*(1-q-al+ga))*(be*(1-q-al+ga)+q**i*ga*(1-q-be+de))
                        assert (1-q)*(p(w)-p(X+'ED'+Y))==Th(r)*p(X+'A'+Y); cnt+=1
                    if c=='DA': assert p(w)==q*p(X+'AD'+Y)+lam(M)*p(X+'A'+Y)
                    if c=='AE': assert p(w)==q*p(X+'EA'+Y)+lam(M)*p(X+'A'+Y)
                if N and w[-1]=='D': assert be*p(w)==de*p(w[:-1]+'E')+lam(M)*p(w[:-1])
                if N and w[0]=='E': assert al*p(w)==ga*p('D'+w[1:])+lam(M)*p(w[1:])
                # mirror
                ws=''.join({'D':'E','E':'D','A':'A'}[c] for c in reversed(w))
                assert weights_by_tableaux(ws,be,al,de,ga,q)==p(w)
                # the recurrence with all its terms, every letter D
                for i,c in enumerate(w):
                    if c!='D': continue
                    X,Y=w[:i],w[i+1:]; w1=X+Y
                    x=sum(z!='D' for z in Y); y=x+sum(z=='D' for z in w1)+r
                    S1=S2=S3=F(0); e=0
                    def pair(k): return p(w1[:k]+'D'+w1[k+1:])+p(w1[:k]+'E'+w1[k+1:])
                    for k in range(i,len(w1)):
                        if w1[k]=='E': S1+=q**e*pair(k); e+=1
                        elif w1[k]=='A': S1+=q**e*p(w1); e+=1
                    e=0
                    for k in range(len(w1)-1,-1,-1):
                        if w1[k]=='D': S2+=q**e*pair(k); e+=1
                        elif w1[k]=='A': S2+=q**e*p(w1); e+=1
                    e=0
                    for k in range(0,i):
                        if w1[k]=='E': S3+=q**e*pair(k); e+=1
                        elif w1[k]=='A': S3+=q**e*p(w1); e+=1
                    assert p(w)==al*be*S1+al*q**x*p(w1)+al*de*q**x*S2+de*q**y*p(w1)+ga*de*q**y*S3
        print('trial',trial,'sizes',sizes,'words with a neighbouring pair DE',cnt,'all OK')
