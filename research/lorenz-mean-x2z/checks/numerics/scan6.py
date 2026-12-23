from thr2 import *
for S,B in ((10,8/3),(100,2),(300,1),(3,1)):
    rH=S*(S+B+3)/(S-B-1)
    for f in (.5,.9,.99,1.0,1.003,1.01):
        r=1+(rH-1)*f; print(S,round(B,2),f,["%.2e"%(float(solve(S,r,B,d,[],sharp=False)[0])-1) for d in (4,6)],flush=True)
