"""i.i.d. landscape (which satisfies (i)-(iii)): Rosenberg's section 2 definition does not make an
adaptive algorithm myopic or even uphill. Compare greedy with walking straight to the nearest peak.
Predicted limits: greedy e-1=1.7183, nearest peak 1+1/e=1.3679. Monte Carlo over landscapes."""
import numpy as np
rng=np.random.default_rng(7)
for n,rep in ((8,400),(12,100),(16,20),(20,4),(23,1)):
    D=2**n; x=np.arange(D,dtype=np.int64); R=[]
    for _ in range(rep):
        f=rng.random(D); mx=np.zeros(D); nx=np.zeros(D,dtype=np.int32)
        for j in range(n):
            g=f[x^(1<<j)]; w=g>mx; mx=np.where(w,g,mx); nx[w]=(x^(1<<j))[w]
        pk=f>mx
        L=np.zeros(D,dtype=np.int16); pos=x.copy()
        while True:
            go=~pk[pos]
            if not go.any(): break
            L+=go; pos=np.where(go,nx[pos],pos)
        def reach(uphill):
            d=np.where(pk,0,99).astype(np.int16); k=0
            while (d==99).any() and k<n+5:
                hit=np.zeros(D,bool)
                for j in range(n):
                    y=x^(1<<j); h=d[y]==k
                    if uphill: h&=f[y]>f
                    hit|=h
                d[(d==99)&hit]=k+1; k+=1
            return d.mean()
        R.append((pk.mean(),L.mean(),reach(False),reach(True)))
    print(n,rep,"peak frac %.4f greedy %.4f nearest-peak %.4f nearest-peak strictly uphill %.4f"%tuple(np.mean(R,0)),flush=True)
print("e-1 =",np.e-1," 1+1/e =",1+1/np.e)
