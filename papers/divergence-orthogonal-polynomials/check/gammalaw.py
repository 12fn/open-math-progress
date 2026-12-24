"""Exponential moments of the second Laguerre polynomial for the Gamma law of shape s, by Simpson's rule."""
from math import exp, gamma, sqrt


def gamma_moments(s, t, n=1500):
    """E e^(-tK), E K e^(-tK), with x = v^(1/s) on [0,1] and Simpson's rule"""
    N = sqrt(2 * s * (s + 1))
    def f(x):
        k = (x * x - 2 * (s + 1) * x + s * (s + 1)) / N
        return exp(-t * k - x), k
    A = B = 0.0
    for i in range(n + 1):
        c = (1 if i in (0, n) else 4 if i % 2 else 2) / (3 * n)
        # on [0,1]: s x^(s-1) dx = dv
        x = (i / n)**(1 / s) if i else 0.0
        e, k = f(x)
        A += c * e; B += c * e * k
        x = 1 + 40 * (i / n)**2
        e, k = f(x)
        e *= s * x**(s - 1) * 80 * (i / n)
        A += c * e; B += c * e * k
    return A / gamma(1 + s), B / gamma(1 + s)
