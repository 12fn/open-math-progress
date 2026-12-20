# Shrink a near-feasible configuration about the centroid until strictly feasible; report exact-feasible value.
import numpy as np, re, glob
from optimize import cons, TARGET, OFF
for f in sorted(glob.glob('opt_*.log')):
    txt=open(f).read(); z=np.array([float(x) for x in re.findall(r'[-+]?\d\.\d+e[-+]\d+',txt.split('z=')[1])])
    v=max(0,-cons(z).min()); lam=1-2*v/OFF   # scaling by lam about centroid adds (1-lam)*OFF slack to walls
    w=z.copy(); w[[0,1,3,4,5,7,9]]*=lam
    print(f, 'violation',v,'repaired min slack',cons(w).min(),'value',w[3]+w[7],'minus target',w[3]+w[7]-TARGET)
