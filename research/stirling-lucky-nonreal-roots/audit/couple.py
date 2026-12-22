import numpy as np, math
rng=np.random.default_rng(7); PAST=400000
def run(n):
    U=rng.random(PAST+n+1); s=bytearray(); disc=0; back=U[::-1]
    for i in range(1,n+1):
        u=U[PAST+i]; j=int((2*i-1)*u); s[j:j]=b'\1\1'; f=s.find(1); s[f]=0; I=(f==j)
        pos=PAST+i; Y=True; base=0; L=64; p=len(U)-1-pos+1
        # scan U_{i-1},U_{i-2},...
        while p<len(U):
            c=np.cumsum(np.where(back[p:p+L]<u,1,-1))+base
            if c.max()>0: Y=False;break
            base=c[-1]; p+=len(c); L=min(L*4,100000)
            if base<-60 and base<-40/max(1e-9,1-2*u): break  # later positivity has prob < e^-40-ish
        disc+=(I!=Y)
    return disc
for n,R in((300,200),(3000,60),(20000,10)):
    d=np.array([run(n) for _ in range(R)],float); print(n,'rms discrepancy %.3f'%math.sqrt((d*d).mean()),'mean %.3f'%d.mean(),'n^(1/3)log n %.1f'%(n**(1/3)*math.log(n)),flush=True)
