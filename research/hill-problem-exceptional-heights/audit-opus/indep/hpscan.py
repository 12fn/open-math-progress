import sys,numpy as np, hp
lo,hi,n=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3])
for h in np.geomspace(lo,hi,n):
    T,b=hp.tests(repr(float(h)))
    print('%.6g'%h,' '.join('%+.6e'%float(t.mid()) for t in T),flush=True)
