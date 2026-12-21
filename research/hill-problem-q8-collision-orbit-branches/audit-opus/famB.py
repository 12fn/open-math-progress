import numpy as np, sys
from branches import *
for beta in [0.1,0.05,0.025,0.0125]:
    z0=-beta**2
    v,res,g,t,p=newtonB(z0,[-2.768*beta**3, GSTAR])
    x0=v[0]; py0=py_from(x0,z0,g)
    print(f"beta={beta} x0={x0:.6e} x0/beta^3={x0/beta**3:.5f} beta*ydot={beta*(py0-x0):.6f} res={np.max(abs(res)):.1e} "
          f"G-G*={g-GSTAR:.4e} /b^2={(g-GSTAR)/beta**2:.4f} R3pt x={p[0]:.1e} y={p[1]:.4e} y/beta^3={p[1]/beta**3:.4f} z={p[2]:.4e} r={p[6]:.3e} beta*xdot={beta*(p[3]+p[1]):.5f} pz={p[5]:.1e}")
    sys.stdout.flush()
