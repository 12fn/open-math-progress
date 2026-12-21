"""Both eigendirections, using base/samples.txt after the two ODE checks."""
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, "base")
from pathlib import Path
from samples import read_table, require
from enclose import U, Box, constants, fuzz, interpolant, evaluate, returns, spectral, report

# Unit is 1/100. Each pair is (plus slope, minus slope) for sigma.
limits = {"M": ((217, 230), (-332, -325)), "N": ((128, 136), (-198, -193))}


def check(cells=420):
    data = read_table(Path("base/samples.txt"))
    err = list(map(fuzz, constants()))
    poly = [interpolant(data, j) for j in range(16)]
    boxes = {}
    for n in range(cells):
        left = -21*cells + 42*n
        x = Box(left*U, (left+42)*U).div(2000*cells)
        F = [[evaluate(poly[4*i+j], x, err) for j in range(4)] for i in range(4)]
        M, N = returns(F)
        roots = spectral(M)
        for label, A in (("M", M), ("N", N)):
            for j in range(2):
                entry = A[j][3-j].v
                inv = -(-entry).inv() if j == 0 else entry.inv()
                for r, ev in enumerate(roots):
                    key = ("sigma", "tau")[r] + " " + label + ("+", "-")[j]
                    k = (ev.v - A[j][j].v)*inv
                    lo, hi = limits[label][j ^ r]
                    require(k.inside(lo*U//100, hi*U//100), (key, n, k))
                    old = boxes.get(key, k)
                    boxes[key] = Box(min(old.l, k.l), max(old.u, k.u))
    report(boxes)
    print("PASS both eigendirections on", cells, "cells")


if __name__ == "__main__":
    check()
