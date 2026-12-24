"""Program 1: exact greedy run for every row of table_N3_59.txt by convolution in Fractions-free integers.
Rule: start with one server per centre; add one server where throughput rises most.  Asserts: no tie at any
step, greedy ends at the listed allocation, the listed alternative has the same C and strictly larger throughput."""
import sys,os
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
def column(r,c,N):           # f(n)*prod_{k<=N} min(k,c), integers
    out=[1]*(N+1)
    for n in range(N-1,-1,-1): out[n]=out[n+1]*min(n+1,c)
    p=1
    for n in range(N+1): out[n]*=p; p*=r
    return out
def th(r,c,N):
    g=[1]+[0]*N
    for ri,ci in zip(r,c):
        f=column(ri,ci,N); g=[sum(g[j]*f[n-j] for j in range(n+1)) for n in range(N+1)]
    return F(g[N-1],g[N])
def greedy(r,N,C):
    c=(1,)*len(r); path=[c]
    while sum(c)<C:
        v=sorted(((th(r,c[:i]+(c[i]+1,)+c[i+1:],N),i) for i in range(len(r))),reverse=True)
        assert v[0][0]>v[1][0],("tie",r,N,c)
        i=v[0][1]; c=c[:i]+(c[i]+1,)+c[i+1:]; path.append(c)
    return path
def rows():
    for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'table_N3_59.txt')):
        if l[0]!='#':
            m=list(map(int,l.split())); yield m[0],tuple(m[1:4]),m[4],tuple(m[5:8]),tuple(m[8:11])
if __name__=='__main__':
    seen=[]; worst=F(0)
    for N,r,C,g,b in rows():
        p=greedy(r,N,C); assert p[-1]==g and sum(b)==C and min(b)>=1
        tg,tb=th(r,g,N),th(r,b,N); assert tg<tb; seen.append(N); worst=max(worst,1-tg/tb)
        if N<=5: print(N,r,'path',p,'TH(greedy)',tg,'TH(better)',tb,'loss',float(1-tg/tb))
    assert seen==list(range(3,60)); assert "%.2f"%(100*worst)=="0.17"
    print("largest loss in the table %.2f %%"%(100*worst))
    print("table N=3..59 confirmed, strict at every step")
    print("CHECK PASSED")
