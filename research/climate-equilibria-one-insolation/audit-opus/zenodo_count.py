"""Count branch crossings at each Q in the authors' OWN deposited eps=0 data
(Zenodo 10.5281/zenodo.11083624, unzip and pass the eps0/stationary-solutions dir).
Reads data only; shares no code with the claim under audit."""
import sys, os, numpy as np
d=sys.argv[1]; th=np.arange(0,np.pi,0.01); n=len(th)
br={}
for f in sorted(os.listdir(d)):
    if not f.endswith('.txt'): continue
    v=np.array([float(s.strip().replace('*^','e')) for s in open(os.path.join(d,f)) if s.strip()])
    assert len(v)%(n+1)==0,f
    a=v.reshape(-1,n+1); br[f[:-4]]=a
    asym=np.max(np.abs(a[:,1]-a[:,1+int(round(np.pi/0.01))-0 if False else -1]))
    print(f'{f[:-4]:48s} rows {len(a):4d}  Q {a[:,0].min():8.3f}..{a[:,0].max():8.3f}  dQ {np.median(np.abs(np.diff(a[:,0]))):.3f}  order-monotone {bool(np.all(np.diff(a[:,0])>0) or np.all(np.diff(a[:,0])<0))}')
def at(q,sym=False):
    out=[]
    for k,a in br.items():
        if sym and 'asym' in k: continue
        Q=a[:,0]; m=a[:,1:].mean(1)
        for i in range(len(Q)-1):
            if (Q[i]-q)*(Q[i+1]-q)<0 and abs(Q[i+1]-Q[i])<5:
                t=(q-Q[i])/(Q[i+1]-Q[i]); out.append((k,m[i]+t*(m[i+1]-m[i]),a[i,1+n//2]+t*(a[i+1,1+n//2]-a[i,1+n//2])))
        
    return out
cnt=[(len(at(q)),len(at(q,True)),q) for q in np.arange(255.0123,440,0.05)]
print('max count over Q: all',max(c[0] for c in cnt),' symmetric files only',max(c[1] for c in cnt))
prev=None
for c in cnt:
    if (c[0],c[1])!=prev: print(f'from Q={c[2]:.2f}: all {c[0]}, excluding asym files {c[1]}'); prev=(c[0],c[1])
for q in (294.03,297.0123,299.03,300.03):
    print('Q',q)
    for k,m,e in at(q): print(f'   {k:48s} theta-mean {m:9.4f}  T(equator) {e:9.4f}')
