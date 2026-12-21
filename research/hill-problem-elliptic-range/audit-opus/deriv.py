import numpy as np, json
from scipy.interpolate import CubicSpline
rows = json.load(open('scan.json'))
H = np.array([r['h'] for r in rows]); a1 = np.array([r['a1'] for r in rows]); a0 = np.array([r['a0'] for r in rows])
A1 = CubicSpline(H, a1); A0 = CubicSpline(H, a0)
Hf = np.linspace(0.06, 2.99, 29301)
x1, x0 = A1(Hf), A0(Hf); d1, d0 = A1(Hf, 1), A0(Hf, 1)
Dl = d1**2*x0 - d1*d0*x1 + d0**2
Bs = d1**2*(x1**2-2*x0-2*x0**2) - 2*d1*d0*(x1-x1*x0) + d0**2*(2-x1**2+2*x0)
P1 = 1-x1+x0; Pm1 = 1+x1+x0; Cs = Dl**2*P1*Pm1
Q = Bs**2/Cs
def zc(v, name):
    sc = np.where(np.sign(v[:-1]) != np.sign(v[1:]))[0]
    print(name, 'sign changes near h =', [round(Hf[i], 4) for i in sc])
zc(Dl, 'D_l'); zc(Cs, 'C_s')
dQ = np.gradient(Q, Hf)
zc(dQ, "d/dh (B_s^2/C_s)  [K_s zeros, plus poles of Q at C_s=0]")
# direct angle-based curvature on the elliptic arcs
Delta = x1**2-4*x0
for lo, hi in ((0.06, 0.755), (1.3095, 1.3180)):
    m = (Hf > lo) & (Hf < hi) & (Delta > 0)
    s = np.sqrt(Delta[m]); sig = (x1[m]-s)/2; tau = (x1[m]+s)/2
    ok = (np.abs(sig) < 1) & (np.abs(tau) < 1)
    us = np.arccos(sig[ok])/(2*np.pi); ut = np.arccos(tau[ok])/(2*np.pi); hh = Hf[m][ok]
    dus = np.gradient(us, hh); dut = np.gradient(ut, hh)
    print(f'arc ({lo},{hi}): u_sigma range [{us.min():.5f},{us.max():.5f}] u_tau [{ut.min():.5f},{ut.max():.5f}]')
    print('   du_sigma/dh sign changes', [round(hh[i], 4) for i in np.where(np.diff(np.sign(dus)))[0]],
          ' du_tau/dh sign changes', [round(hh[i], 4) for i in np.where(np.diff(np.sign(dut)))[0]])
    curv = np.gradient(dut/dus, hh)  # d/dh of dw/du ; zero iff d2w/du2 zero
    print('   d2(u_tau)/d(u_sigma)^2 sign changes', [round(hh[i], 4) for i in np.where(np.diff(np.sign(curv)))[0]][:10],
          'min/max dw/du', (dut/dus).min(), (dut/dus).max())
# tau-only elliptic arcs
for lo, hi, col in ((0.06, 0.8315, 1), (1.2845, 1.3180, 1)):
    m = (Hf > lo) & (Hf < hi) & (Delta > 0)
    s = np.sqrt(Delta[m]); tau = (x1[m]+s)/2; ok = np.abs(tau) < 1
    ut = np.arccos(tau[ok])/(2*np.pi); hh = Hf[m][ok]; dut = np.gradient(ut, hh)
    print(f'tau arc ({lo},{hi}): u range [{ut.min():.5f},{ut.max():.5f}], du/dh sign changes',
          [round(hh[i], 4) for i in np.where(np.diff(np.sign(dut)))[0]])
m = (Hf > 1.3) & (Hf < 1.33)
print('near Krein: h, sig, tau'); 
for h in (1.309, 1.312, 1.315, 1.318):
    i = np.argmin(abs(Hf-h)); D = Delta[i]
    print(h, (x1[i]-np.sqrt(max(D,0)))/2, (x1[i]+np.sqrt(max(D,0)))/2, D)
