import numpy as np, sys
from hillks import *
for h in [0.05, 0.2, 0.425, 0.8, 1.0, 1.5, 2.0, 3.0]:
    F1, M1 = monodromy_fd(h); F2, M2 = monodromy5(h)
    t = tests(h, F1, M1)
    D = t['Delta']; a1 = t['a1']; a0 = t['a0']
    lam = np.roots([1, -a1, a0])
    print(f"h={h}: |F_fd-F5|={np.abs(F1-F2).max():.2e} |M_fd-M5|={np.abs(M1-M2).max():.2e} "
          f"offblock={t['off']:.1e} minus-vs-plus={t['minusdiff']:.1e} Delta={D:.6g} indices={np.sort_complex(lam)}")
    eps = h**1.5/np.sqrt(2)
    if h <= 0.2:
        b0 = np.sqrt(135)/8
        print('   small-eps prediction', 1-np.pi**2*eps**2/2 - np.pi**2*b0*eps**3, 1-np.pi**2*eps**2/2 + np.pi**2*b0*eps**3)
