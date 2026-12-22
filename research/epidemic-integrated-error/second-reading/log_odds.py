"""Test of estimate (5) in the proof of 5(f) in ../small-seeds.md, at all times.
Prints the largest value of |log-odds of c - (lambda t - L)| / (a (1 + m_+)) over 72 random admissible seeds
on each network, with log(1/c_0) from 0.001 to 30. Separate integration in numpy. Floating point, not a proof."""
from math import exp

import numpy as np

from networks import NETWORKS, Network

rng = np.random.default_rng(7)
for name, (weights, rates) in NETWORKS.items():
    for eps in (1e-2, 1e-3):
        net = Network(weights, rates, eps)
        A, B, a, omega = net.A, net.B, net.a, net.omega
        seeds = []
        for ell in (1e-3, .05, .7, 3, 10, 30):
            for _ in range(12):
                u = omega * rng.random(net.n)
                c, target = omega @ u, exp(-ell)
                # Scale towards 0 or towards omega until the seed fraction is e^-ell.
                seeds.append(u * target / c if target <= c else omega - (omega - u) * (1 - target) / (1 - c))
        X = np.array(seeds)
        assert (X >= 0).all() and (X <= omega + 1e-15).all()
        L = np.log(((omega - X) @ omega) / (X @ omega))

        def slope(Y):
            return Y @ A - a * Y * (Y @ B)

        t, worst, end = 0., 0., (L.max() + 12) / net.lam
        while t < end:
            m = net.lam * t - L
            use = m < 14                                  # beyond this 1 - c has too few digits
            odds = np.log((X @ omega) / ((omega - X) @ omega))
            ratio = (np.abs(odds - m) / (a * (1 + np.maximum(m, 0))))[use]
            if ratio.size:
                worst = max(worst, ratio.max())
            h = .05 if t < 30 else .5
            k1 = slope(X)
            k2 = slope(X + h / 2 * k1)
            k3 = slope(X + h / 2 * k2)
            k4 = slope(X + h * k3)
            X = X + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
            t += h
        print(f"{name:44s} R_0-1 = {eps:.0e}  largest value {worst:.3f}")
        assert worst < .2
