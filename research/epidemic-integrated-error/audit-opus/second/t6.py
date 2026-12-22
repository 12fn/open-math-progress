from ref import *
import math
print('F: fixed network, fixed R0, parallel seed, c0 -> 0: sup E -> 1 when lam_max > w')
for n in ('P3w','T4','P3e'):
  B,d=NET[n]
  for e in ('0.5','0.1'):
    R=[run(B,d,e,1,l) for l in (-10,-100,-1000,-10000)]
    print(' ',n,e,'lam-w %.3e'%float(R[0]['lam']-R[0]['w']),'sup E',['%.5f'%r['supE'] for r in R],'with lam_max',['%.5f'%r['supAlt'] for r in R],flush=True)
print('G: one-node seeds, tiny: sup E/eps, slope w then slope lam_max')
for n in ('P3w','T4'):
  B,d=NET[n]
  for e in ('1e-2','1e-3','1e-4'):
    R=[run(B,d,e,[1]+[0]*(len(d)-1),l) for l in (-30,-300,-3000)]
    print(' ',n,e,['%.3f'%(r['supE']/float(e)) for r in R],['%.4f'%(r['supAlt']/float(e)) for r in R],flush=True)
print('L: paper Lemma 10: argument of artanh in Upsilon(-kappa), kappa=eps^2, s=2, and dUpsilon/dkappa')
B,d=NET['P3w']
for e in ('1e-2','1e-3','1e-4'):
  _,_,ep,x,w,v=setup(B,d,e); k=ep**2
  arg=lambda c,k: 2*w/mp.sqrt(w*(w+k))*(c-mp.mpf(1)/2)
  thr=(1-mp.sqrt(1-k/w))/2
  U=lambda c,k: mp.atanh(arg(c,k))
  D=lambda c: (U(c,w*mp.mpf(10)**-12*c)-U(c,-w*mp.mpf(10)**-12*c))/(2*w*mp.mpf(10)**-12*c)
  print(' ',e,'arg at c0=eps^2: %s'%mp.nstr(arg(ep**2,-k),12),'undefined below c0 =',mp.nstr(thr,5),'= %s * eps'%mp.nstr(thr/ep,5),'w*|dU| at c0=.3: %s'%mp.nstr(w*abs(D(mp.mpf('.3'))),5),' 8*w*c0*|dU| at c0=eps^2:',mp.nstr(8*w*ep**2*abs(D(ep**2)),5))
