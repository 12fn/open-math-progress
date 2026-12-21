import numpy as np, time, sys
from shoot import *
h=0.4253432181043  # q=8 base crossing; quick test of event counting on vertical-ish orbit
x0=1e-3
st=(x0,0.0,h,0.0,x0*(2.23-2*h)/(2*h),0.0)
t=time.time(); out,g,minr=run(st,9); print("time",time.time()-t,"minr",minr)
for k,(s,y) in enumerate(out):
    p=phys(y); print(k+1, "s=%.4f"%s, "z=%.3e r=%.3e x=%.2e y=%.2e vx=%.2e vy=%.2e"%(p[2],p[6],p[0],p[1],p[3],p[4]))
