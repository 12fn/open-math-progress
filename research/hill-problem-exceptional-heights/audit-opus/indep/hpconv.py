import hp,sys
from flint import arb
D='../../data/'
fn,i,SUB,KK=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
hp.SUB=SUB; hp.KK=KK
t=open(D+fn).read().split('\n')[i].split(); mode=int(t[0]); n,d=int(t[2]),int(t[3])
v=list(map(int,t[5:])); mids=v[::2]; rads=v[1::2]
p=arb(n)/arb(d)
if mode==0: F=hp.F_of(p)
else: F=hp.Ftilde(1/p.sqrt())*p.sqrt()
diffs=[abs(float((F[k//4,k%4]-arb(mids[k])/arb(2)**320).mid())) for k in range(16)]
ex=[ (dd, rads[k]/2**320) for k,dd in enumerate(diffs)]
print(fn,i,'SUB',SUB,'K',KK,'max diff %.3e'%max(diffs),'worst diff/radius %.3g'%max(dd/r for dd,r in ex))
