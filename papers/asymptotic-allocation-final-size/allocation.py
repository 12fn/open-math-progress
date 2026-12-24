#!/usr/bin/env python3
"""A small calculator for the equations of the paper, in ordinary floating point numbers.

usage: python3 allocation.py          the tables of README.md
       python3 allocation.py search   the authors' example with three groups: best allocation on a grid

The groups have the sizes N[j], with sum 1. C[j][k] is the mean number of contacts of one member of group j with members of
group k. v[j] is the vaccinated part of group j. The vaccine multiplies the risk per contact by eps. All groups are equally
susceptible and infective, apart from their contacts. This is a statement about equations and no advice on vaccination.
"""
import sys
from math import exp


def radius(C):
    """Spectral radius of a matrix with non-negative entries, by power iteration for C + 1."""
    x = [1.0] * len(C)
    for _ in range(5000):
        y = [x[j] + sum(c * t for c, t in zip(C[j], x)) for j in range(len(C))]
        top = max(y)
        x = [t / top for t in y]
    return top - 1


def infected(N, C, eps, v, R0):
    """The largest solution z of N_j - z_j = (N_j - v_j) exp(-L_j) + v_j exp(-eps L_j), L_j = b sum_k C_jk z_k / N_k."""
    n = len(N)
    b = R0 / radius(C)
    z = list(N)
    for _ in range(200000):
        L = [b * sum(C[j][k] * z[k] / N[k] for k in range(n)) for j in range(n)]
        new = [N[j] - (N[j] - v[j]) * exp(-L[j]) - v[j] * exp(-eps * L[j]) for j in range(n)]
        step = max(abs(s - t) for s, t in zip(new, z))
        z = new
        if step < 1e-15:
            break
    return z


THREE = dict(N=[.25, .5, .25], C=[[1, 4, 4], [2, 8, 8], [4, 16, 16]], eps=.2)
PAIR = dict(N=[.5, .5], C=[[0, 1], [1, 0]], eps=.2)


def percent(model, v, R0):
    return "%.1f %%" % (100 * sum(infected(v=v, R0=R0, **model)))


def tables():
    """The two tables of README.md as text."""
    out = ["| R0 | first the group with most contacts | first the group with fewest contacts |", "|---|---|---|"]
    for R0 in (3, 5, 10, 20):
        out.append("| %d | %s | %s |" % (R0, percent(THREE, [0, .15, .25], R0), percent(THREE, [.25, .15, 0], R0)))
    second = ["| R0 | everything to one group | half to each group |", "|---|---|---|"]
    for R0 in (3, 4, 6, 10, 20):
        second.append("| %d | %s | %s |" % (R0, percent(PAIR, [.5, 0], R0), percent(PAIR, [.25, .25], R0)))
    return "\n".join(out), "\n".join(second)


def best_on_grid(R0, steps=20):
    """Best allocation of 40 % in the example with three groups, all v_j multiples of 0.25 / steps."""
    h = .25 / steps
    todo = [(i * h, .4 - (i + k) * h, k * h) for i in range(steps + 1) for k in range(steps + 1) if .4 - (i + k) * h > -1e-9]
    return min(todo, key=lambda v: sum(infected(v=v, R0=R0, **THREE)))


if __name__ == "__main__":
    if sys.argv[1:] == ["search"]:
        for R0 in (3, 5, 5.7, 5.8, 7, 10, 20):
            print("R0 = %-4s best on the grid: (%.4g, %.4g, %.4g)" % ((R0,) + tuple(round(abs(t), 4) for t in best_on_grid(R0))))
    elif sys.argv[1:]:
        sys.exit(__doc__)
    else:
        print("\n\n".join(tables()))
