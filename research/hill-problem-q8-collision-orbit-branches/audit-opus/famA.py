import numpy as np, sys
from branches import *
h=HSTAR
for x0 in [0.02,0.01,0.005,0.0025]:
    for guess in ([h, x0*2.6218],[h, 0.0]):
        try:
            v,res,g,t,p,c=newton(x0,guess,'apex',None)
        except Exception as e:
            print(x0,guess,'fail',e); continue
        print(f"x0={x0} guess_py={guess[1]:.5f} -> z0={v[0]:.12f} py0={v[1]:.12e} py0/x0={v[1]/x0:.6f} res={np.max(abs(res)):.1e} "
              f"Gam-G*={g-GSTAR:.4e} (G-G*)/x0^2={(g-GSTAR)/x0**2:.5f} quarterT/T*={t and p is not None and 0} R3pt: x={p[0]:.2e} y={p[1]:.6e} z={p[2]:.10f} px={p[3]:.4e} pz={p[5]:.1e} cond={c:.1e}")
        sys.stdout.flush()
