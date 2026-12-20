# Dense independent check of the scalar estimates (4): A(t,z), B(t,z) >= (K - 0.7 t) sqrt(1+z^2)
# on 0<=t<=1/3, |z|<=1, computing A,B directly from the multiplier table (not from §3 bounds).
import numpy as np
r=np.sqrt(5-2*np.sqrt(5)); p=(1-r*r)/(2*r); K=2+r; b=0.7
def W(z,u,v): return np.abs(u-v*z)+np.abs(u*z+v)
t,z=np.meshgrid(np.linspace(0,1/3,2001),np.linspace(-1,1,4001),indexing='ij')
h=np.sqrt(1+z*z)
A=W(z,t,1)+(1-p*(r-t))*W(z,0,-1)+(r/2)*W(z,-1,-p)+(r/2-t)*W(z,1,-p)
B=W(z,t,1)+(1+t/r)/2*W(z,r,1)+(1-t/r)/2*W(z,-r,1)
gA=A-(K-b*t)*h; gB=B-(K-b*t)*h
for n,g in (("A",gA),("B",gB)):
    i=np.unravel_index(np.argmin(g),g.shape)
    print(f"min gap {n} = {g[i]:.3e} at t={t[i]:.4f} z={z[i]:.4f}")
    mask=(t>1e-3)|(np.abs(z)>1e-3)
    print(f"  min gap {n} away from (0,0) = {g[mask].min():.3e}")
# sanity: multiplier normal sums
print("A normal sum at t=.2:", (1-p*(r-.2))*np.array([0,-1])+r/2*np.array([-1,-p])+(r/2-.2)*np.array([1,-p]))
print("B normal sum at t=.2:", (1+.2/r)/2*np.array([r,1])+(1-.2/r)/2*np.array([-r,1]))
print("p =",p," p<=1/3:",p<=1/3, " bM =", b*(5+r*r)/(2*r*(2+r)))
