"""Written by the first referee, who printed the sign words and root counts. The assertions were added when this page was built."""
import sys
if sys.flags.optimize or not __debug__: sys.exit("refusing to run with -O: this program relies on assert")
from ext_h import *
WORD={4:'++++++++++--++',10:'++++++++--++++'}
for h in (4,10):
    a=[1]*14; K=F(h,2)**7; print("n=7 a=2/(1+p^%d)"%h,sg(hdets(mk(a,K))),[str(hdets(mk(a,K))[i]) for i in (8,9,10,12)])
    s0=sg(hdets(mk(a,K))); assert s0==WORD[h], "sign word for n=7"
    assert rhp(mk(a,K))==(4-10,0), "root count for n=7"
    for n in (9,11,13):
        for _ in range(4):
            b=10
            while True:
                s=sg(hdets(mk(a+[b],K*b)))
                if s=='+'+s0: break
                b*=10; assert b<=10**12, "Lemma B: no fast rate found"
            a=a+[b]; K*=b; s0=s
        print(" n",n,"extra rates",a[14:],s0)
        P=mk(a,K); u=(rhp(P)[0]+2*n)//2; print("   unstable",u,"last odd dets D_{2n-5},D_{2n-3},D_{2n-1}:",s0[2*n-6],s0[2*n-4],s0[2*n-2])
        assert s0=='+'*(2*n-14)+WORD[h] and u==4 and rhp(P)[1]==0, "n=%d"%n
# lemma A: just above R1 all D_i>0 for i<=2n-2
rng=random.Random(2)
for n in (3,5,7,9):
    a=[F(rng.randint(1,50)) for _ in range(2*n)]; w,Rr=thresholds(a); K=F(int(Rr[0]*(1+mp.mpf(10)**-6)*10**6)+1,10**6); s=sg(hdets(mk(a,K))); print(n,s)
    assert s=='+'*(2*n-2)+'--', "Proposition A"
