import sys, time
from brute import RmH, rat
m = int(sys.argv[1]); Hmax = int(sys.argv[2])
for H in range(1, Hmax+1):
    t=time.time(); r, w = RmH(m, H)
    print(m, H, r, rat(r), [a+1 for a in w], f"{time.time()-t:.1f}s", flush=True)
