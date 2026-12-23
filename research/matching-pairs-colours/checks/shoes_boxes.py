"""Certified adaptive box check of  Dhat(x,beta) = c^2/(1+c^2) - Y(x,beta) < l*  for eps=sqrt(beta) in [E0,1], c=s/eps in [0.49,4],
s=x/(1-x).  Y increases with s and decreases with eps (proof.md, Lemma S4), so on [s0,s1]x[e0,e1]
   Dhat <= X(s1/e0) - Y(s0,e1).   Truncating the sum for Y (all terms >=0) keeps a lower bound.
Double precision, with a safety allowance TOL far above the rounding error (proof.md, Lemma S5).
usage: shoes_boxes.py E0 [arb] [limit=L]
limit=L tests another limit instead of 0.199808674053. With E0 = 0.01 the limit 0.1965 is too low and must end with
FAILED (exit 1). (0.1988 still passes, rightly: for eps >= 0.01 the maximum is only about 0.1969.)
'arb' repeats the final box list in Arb ball arithmetic, scalar code, same formula summed by recurrences"""
import sys,math,numpy as np
E0=float(sys.argv[1]); TOL=1e-9; LIM=([a[6:] for a in sys.argv if a.startswith('limit=')]+['0.199808674053'])[0]; LS=float(LIM)
def Y(s,e):                                          # vectors; sum over k<=K
    x=s/(1+s); q=1/(1+s); b=1-e*e; K=int(5.0/e.min())+3
    k=np.arange(K+1)[None,:]; x,q,b=x[:,None],q[:,None],b[:,None]
    bk=np.where(k==0,1.0,b**k); a=x+q*bk; u=q*bk
    return (x*q**k*((1+a)*a**k-(1+u)*u**k)).sum(1)
def X(c): return c*c/(1+c*c)
if __name__=="__main__":
    ls0,ls1=math.log(.49*E0),math.log(4.0); le0=math.log(E0)
    st=np.array([(ls0+(ls1-ls0)*i/64,ls0+(ls1-ls0)*(i+1)/64,le0*(1-j/64),le0*(1-(j+1)/64)) for i in range(64) for j in range(64)])
    done=0; final=[]; lev=0; best=9
    while len(st):
        s0,s1,e0,e1=np.exp(st[:,0])*(1-1e-13),np.exp(st[:,1])*(1+1e-13),np.exp(st[:,2])*(1-1e-13),np.minimum(1,np.exp(st[:,3])*(1+1e-13))
        out=(s1/e0<.49)|(s0/e1>4)                     # box entirely outside the c-range
        ok=out|(X(s1/e0)<LS-TOL)
        idx=np.where(~ok)[0]; idx=idx[np.argsort(e1[idx])]; v=np.zeros(len(st))
        for i in range(0,len(idx),4000):
            I=idx[i:i+4000]; v[I]=X(s1[I]/e0[I])-Y(s0[I],e1[I])
        good=v[idx]<LS-TOL; ok[idx[good]]=True
        if good.any(): best=min(best,(LS-v[idx[good]]).min())
        final+=[tuple(z) for z in np.stack([s0,s1,e0,e1],1)[idx[good]]]
        r=st[~ok]; done+=int(ok.sum()); lev+=1
        print("level",lev,"open",len(r),"closed",done,flush=True)
        I=np.argsort(-v[~ok])[:2000] if len(r) else []  # the worst open boxes: is the limit already exceeded at their centre?
        if len(r):
            s,e=np.exp((r[I,0]+r[I,1])/2),np.exp((r[I,2]+r[I,3])/2); d=np.where((s/e>.49)&(s/e<4),X(s/e)-Y(s,e),0); j=d.argmax()
            if d[j]>LS+TOL: sys.exit("FAILED: Dhat = %.6f > %s at c = %.4f, eps = %.5f"%(d[j],LIM,s[j]/e[j],e[j]))
        if len(r)>3_000_000 or lev>14: sys.exit("FAILED")
        ms=(r[:,0]+r[:,1])/2; me=(r[:,2]+r[:,3])/2
        st=np.concatenate([np.stack(z,1) for z in ((r[:,0],ms,r[:,2],me),(ms,r[:,1],r[:,2],me),(r[:,0],ms,me,r[:,3]),(ms,r[:,1],me,r[:,3]))]) if len(r) else r
    print("CERTIFIED (double + TOL): boxes",done,"needing Y:",len(final),"smallest accepted room",best)
    if "arb" in sys.argv:
        from flint import arb,ctx
        ctx.prec=80; L=arb(LIM); bad=0
        for n,(s0,s1,e0,e1) in enumerate(final):
            s0,s1,e0,e1=map(arb,(s0,s1,e0,e1)); x=s0/(1+s0); q=1-x; b=1-e1*e1; c=s1/e0
            if not b>=0: b=arb(0)
            need=1-1/(1+c*c)-L; tot=arb(0); qk=arb(1); bk=arb(1)
            for k in range(int(5/float(e1))+3):       # recurrences instead of vectorised powers
                u=q*bk; a=x+u; uk=u**k; ak=a**k
                tot+=x*qk*(ak-uk+a*ak-u*uk); qk*=q; bk*=b
                if k%8==7 and tot>need: break
            if not tot>need: bad+=1
        print("Arb recheck of",len(final),"boxes: failures",bad)
        if bad: sys.exit("FAILED")
