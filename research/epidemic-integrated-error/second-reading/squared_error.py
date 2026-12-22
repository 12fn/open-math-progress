"""Test of 5(g) in ../small-seeds.md: if (R_0-1) log^2(1/c_0) = k, the integral of E^2 tends to s K_f^2 k/6.
"outside" is the part where the log-odds of q_lambda exceed 12 in size. Floating point, not a proof."""
from math import sqrt

from networks import NETWORKS, Network, one_node

EPS = (1e-2, 1e-3, 1e-4, 1e-5)
print("Integral of E^2. Columns: R_0-1 = " + ", ".join(f"{e:.0e}" for e in EPS) + ", then the limit")
for name, (weights, rates) in NETWORKS.items():
    print(name)
    for k in (1., 9.):
        for label in ("parallel", "first node"):
            row, errors = [], []
            for eps in EPS:
                net = Network(weights, rates, eps)
                shape = None if label == "parallel" else one_node(net.n, 0)
                result = net.run(sqrt(k / eps), shape, cut=12, step=.8)
                limit = net.s * net.Kf**2 * k / 6
                row.append(f"{result['I2']:.6f}")
                errors.append(abs(result["I2"] - limit))
            print(f"  k = {k:g}  {label:10s} " + " ".join(row)
                  + f"  limit {limit:.6f}  outside {result['outside']:.0e}")
            assert errors[-1] < errors[0] and errors[-1] < 5e-4 and result["outside"] < 1e-10

print("Path, with (R_0-1) log^2(1/c_0) = (R_0-1)^(-1/2), which tends to infinity:")
for eps in EPS[:3]:
    net = Network(*NETWORKS["path, curing rates 1, 1.7, 0.6"], eps)
    print(f"  R_0-1 = {eps:.0e}  integral of E^2 = {net.run(eps**-.75)['I2']:.6f}")
