import hp
from flint import arb
from fractions import Fraction as Q
D='../../data/'
for fn,idx in [('00.txt',[0,40,79]),('03.txt',[10]),('10.txt',[5]),('30.txt',[0,47]),('31.txt',[0,5,9])]:
    lines=open(D+fn).read().split('\n')[:-1]
    for i in idx:
        t=lines[i].split(); mode=int(t[0]); n,d=int(t[2]),int(t[3])
        v=list(map(int,t[5:])); mids=v[::2]; rads=v[1::2]
        p=arb(n)/arb(d)
        if mode==0:
            eps=p; F=hp.F_of(eps)
        else:
            eps=1/p.sqrt(); F=hp.Ftilde(eps)*p.sqrt()
        worst=0; scale=0
        for k in range(16):
            mid=arb(mids[k])/arb(2)**320
            diff=abs(float((F[k//4,k%4]-mid).mid())); worst=max(worst,diff); scale=max(scale,abs(float(mid.mid())))
        print(fn,i,'mode',mode,'p=%.6g'%float(p.mid()),'max|hp - enclosure mid| = %.2e (scale %.2g, their max radius %.1e)'%(worst,scale,max(rads)/2**320),flush=True)
