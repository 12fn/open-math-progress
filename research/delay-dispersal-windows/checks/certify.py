# Exact program for the nine examples: rational enclosures of exp(-x) and an exact pivot test (fractions only, no floating point).
# usage: python3 certify.py                       the nine examples
#        python3 certify.py --altered dispersal   a wrong dispersal value  \  both must end with
#        python3 certify.py --altered reducible   two patches cut apart    /  REJECTED and exit code 1
import sys
from fractions import Fraction as Q
if not __debug__: sys.exit('refusing to run under -O')
SC=10**60
def reject(msg): print('REJECTED:',msg); sys.exit(1)
def enc(x):               # lo<=exp(-x)<=hi, x>=0 rational
    n=0
    while x>Q(1,2): x/=2; n+=1
    t=Q(1); a=Q(0); k=0
    while k<44:
        a+=t; k+=1; t=t*(-x)/k
    err=abs(t); lo,hi=a-err,a+err      # alternating, decreasing terms
    rd=lambda v,up: Q(-((-v.numerator*SC)//v.denominator) if up else (v.numerator*SC)//v.denominator,SC)
    lo,hi=rd(lo,0),rd(hi,1)
    for _ in range(n): lo,hi=rd(lo*lo,0),rd(hi*hi,1)
    assert 0<=lo<=hi; return lo,hi
def selftest():           # enc against bounds for exp(+x) from the series with positive terms, computed another way
    for x in [Q(0),Q(1,1000),Q(1,3),Q(1,2),Q(7,10),Q(1),Q(5,2),Q(6),Q(20)]:
        s=0; t=Q(1); k=0
        while k<120: s+=t; k+=1; t=t*x/k
        up=s+2*t          # tail: ratio of terms x/k <= 1/6
        lo,hi=enc(x)
        # [lo,hi] and [1/up,1/s] both contain exp(-x): they must meet, and [lo,hi] must be narrow
        if lo*s>1 or hi*up<1 or lo<=0 or hi-lo>Q(1,10**45): reject('self-test: the enclosure of exp(-%s) is wrong'%x)
    print('self-test of the enclosure of exp passed')
def pivots(S,g):          # pivots of I - S diag(g), exact; all > 0 iff rho(S diag g) < 1 (nonsingular M-matrix)
    n=len(g); M=[[(1 if i==j else 0)-S[i][j]*g[j] for j in range(n)] for i in range(n)]
    for k in range(n):
        if M[k][k]<=0: return M[k][k]
        for i in range(k+1,n):
            f=M[i][k]/M[k][k]
            for j in range(k,n): M[i][j]-=f*M[k][j]
    return Q(1)
def sign(S,m,c,t):        # a negative leading minor after positive ones means a principal block, hence S G, has rho > 1
    E=[enc(x*t) for x in m]; L=[1+x*t for x in c]
    if pivots(S,[e[1]*l for e,l in zip(E,L)])>0: return -1
    if pivots(S,[e[0]*l for e,l in zip(E,L)])<0: return 1
    reject('undecided at t = %s'%t)
def check(name,S,m,c,ts,pat,equal_m=None,sym=True):
    n=len(m); S=[[Q(x) for x in r] for r in S]; m=[Q(x) for x in m]; c=[Q(x) for x in c]
    if not all(x>0 for r in S for x in r): reject(name+': S must have positive entries only (this makes it irreducible)')
    if not all(sum(S[i][j] for i in range(n))==1 for j in range(n)): reject(name+': a column of S does not sum to 1')
    if sym and not (all(S[i][j]==S[j][i] for i in range(n) for j in range(n)) and sum(c)>sum(m)): reject(name+': S not symmetric, or mean c <= mean m')
    if equal_m and len(set(m))!=1: reject(name+': mortality not equal')
    r=''.join('+' if sign(S,m,c,Q(t))>0 else '-' for t in ts)
    if r!=pat: reject('%s: signs of lambda-1 are %s, claimed %s'%(name,r,pat))
    print(name,'| t =',', '.join(ts),'| sign(lambda-1) =',r)
def two(d): d=Q(d); return [[1-d,d],[d,1-d]]
def pool(pi,d): d=Q(d); n=len(pi); return [[(1-d if i==j else 0)+d*Q(pi[i]) for j in range(n)] for i in range(n)]
def main():
    selftest()
    check('ratio 1000: m=(10,1/100) c=(50,1/10) d=3/10',two('3/10'),['10','1/100'],['50','1/10'],['1/20','2','50','2000'],'+-+-')
    check('ratio 5: m=(5,1) c=(0,6.475) d=0.6458',two('0.6458'),['5','1'],['0','6.475'],['0.063','0.315','0.69','6'],'+-+-')
    check('ratio 5, c equal: m=(5,1) c=3.0916 d=0.38784',two('0.38784'),['5','1'],['3.0916','3.0916'],['0.042','0.204','0.435','6'],'+-+-')
    check('ratio 2, c equal: m=(2,1) c=1.50128 d=0.105776',two('0.105776'),['2','1'],['1.50128','1.50128'],['0.0126','0.0547','0.101','6'],'+-+-')
    check('ratio 3/2, c equal: m=(3/2,1) c=1.25012667 d=0.039275',two('0.039275'),['3/2','1'],['1.25012667']*2,['0.005','0.022','0.0396','6'],'+-+-')
    check('equal m, 3 patches, S=(1-d)I+dJ/3, d=0.014836, c=(1.119115,0.94075,0.94075)',pool(['1/3']*3,'0.014836'),['1']*3,['1.119115','0.94075','0.94075'],['0.0045','0.0193','0.0344','5'],'+-+-',equal_m=True)
    check('equal m, 10 patches, S=(1-d)I+dJ/10, d=0.1341, c=(1.64511, 9 x 0.94377)',pool(['1/10']*10,'0.1341'),['1']*10,['1.64511']+['0.94377']*9,['0.0386','0.1516','0.2713','5'],'+-+-',equal_m=True)
    # two patches, equal mortality, S not symmetric: weights (1/3,2/3); pi-mean c > 1
    if not Q('1.119115')/3+2*Q('0.94075')/3>1: reject('pi-mean of c is not above 1')
    check('equal m, 2 patches, S not symmetric (pool 1/3,2/3), d=0.014836, c=(1.119115,0.94075)',pool(['1/3','2/3'],'0.014836'),['1']*2,['1.119115','0.94075'],['0.0045','0.0193','0.0344','5'],'+-+-',equal_m=True,sym=False)
    # four patches, equal mortality, symmetric positive S, three windows
    off={(0,1):'1.75e-11',(0,2):'1.7e-14',(0,3):'0.049491',(1,2):'2e-14',(1,3):'1.6e-14',(2,3):'0.00022562'}
    S=[[Q(0)]*4 for _ in range(4)]
    for (i,j),x in off.items(): S[i][j]=S[j][i]=Q(x)
    for i in range(4): S[i][i]=1-sum(S[i])
    c=['0.7269402006','1.0000381907','1.0081711804','1.2648530006']
    print('   S off-diagonal',off,'c',c)
    check('equal m, 4 patches, 3 windows',S,['1']*4,c,['0.000038','0.000116','0.00327','0.0362','0.0777','5'],'+-+-+-',equal_m=True)
    print('ALL CERTIFIED')
if __name__=='__main__':
    a=sys.argv[1:]
    if a==[]: main()
    elif a==['--altered','dispersal']:
        selftest(); check('ratio 2 with d=0.106',two('0.106'),['2','1'],['1.50128','1.50128'],['0.0126','0.0547','0.101','6'],'+-+-')
    elif a==['--altered','reducible']:
        selftest(); check('ratio 1000 with d=0',two('0'),['10','1/100'],['50','1/10'],['1/20','2','50','2000'],'+-+-')
    else: print('usage: python3 certify.py [--altered dispersal|reducible]',file=sys.stderr); sys.exit(64)
