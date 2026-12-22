"""Standalone verifier. Python standard library only, no search imports."""
from fractions import Fraction as F
from itertools import permutations
import json
from math import factorial, gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent


def require(flag, msg):
    if not flag:
        raise ValueError(msg)


def vector(v, n):
    require(type(v) is list and len(v) == n and
            all(type(i) is int and i > 0 for i in v) and gcd(*v) == 1,
            "expected primitive positive integer vector")
    return v


def check_loads(data):
    require(set(data) == {"rows", "gap"} and len(data["rows"]) == 4, "schema")
    inputs = [[1,1,13], [2,1,12], [3,1,11], [1,1,1]]
    values, points = [], []
    for requested, row in zip(inputs, data["rows"]):
        weights, counts, rate = row
        p, q, r = vector(weights, 3)
        require(weights == requested, "wrong load")
        n = sum(weights)
        points.append([F(w, n) for w in weights])
        vector(counts, 4)
        z = sum(counts)
        # State labels are time increments at stations 2,3. Using the
        # blocking recurrence, reconstruct destination and elapsed cost.
        states = [(0,0), (1,0), (0,1), (1,1)]
        incoming = [0]*4
        elapsed = 0
        for mass, (u,v) in zip(counts, states):
            # Previous departures relative to leaving station 1.
            prev = [0,u,u+v]
            for k, w in enumerate(weights):
                now = []
                for j in range(3):
                    service_end = (prev[j] if j == 0 else now[j-1]) + int(j == k)
                    now.append(max(service_end, prev[min(j+1,2)]))
                target = (now[1]-now[0], now[2]-now[1])
                incoming[states.index(target)] += mass*w
                elapsed += mass*w*(now[-1]-prev[-1])
        require(incoming == [n*x for x in counts], "stationarity")
        require(elapsed == n*counts[0]+(q+r)*counts[1]+r*sum(counts[2:]), "last stop")
        a,b = vector(rate, 2)
        require(a*elapsed == b*z*n, "stationary throughput")
        require(a*(n**4-(p*q+p*r+q*r)*n**2-p*p*r*r) == b*n**4, "Prop. 2")
        values.append(F(a,b))
    require(all(l+r == 2*b for l,b,r in zip(*points[:3])), "midpoint")
    gap = values[0]+values[2]-2*values[1]
    require(gap == F(*vector(data["gap"],2)) and gap > 0, "gap")
    print("rates", *values, "gap", gap)


def period_cost(word):
    # Absolute station departure times. A repeated shape implies every
    # later departure translates by the same amount each orbit.
    m = len(word)
    prev = [0]*m
    seen = {}
    cycles = 0
    while True:
        shape = tuple(v-prev[-1] for v in prev)
        if shape in seen:
            earlier, stamp = seen[shape]
            return F(prev[-1]-stamp, cycles-earlier)
        seen[shape] = cycles, prev[-1]
        require(len(seen) <= 2**(m-1), "shape count")
        for k in word:
            now = []
            for j in range(m):
                start = prev[0] if j == 0 else now[-1]
                release = prev[j+1] if j+1 < m else prev[-1]
                now.append(max(release, start + int(j == k)))
            prev = now
        cycles += 1


def check_schedules(data):
    require(type(data) is list and len(data) == 8, "schedule schema")
    shares = {}
    for m, row in enumerate(data, 2):
        require(type(row) is list and len(row) == 3 and
                all(type(k) is int for k in row) and row[0] == m, "period")
        # Rotations preserve the rate. Keep station 1 first.
        best = count = total = 0
        for tail in permutations(range(1,m)):
            cost = period_cost((0,)+tail)
            total += m
            if cost > best:
                best, count = cost, 0
            if cost == best:
                count += m
        require(total == factorial(m) and best == (m+1)//2, "bound")
        require(period_cost(tuple(range(m))) == best, "ascending")
        require(period_cost(tuple(reversed(range(m)))) == 1, "descending")
        require(row == [m,best,count], "maximum or multiplicity")
        shares[m] = F(count,total)
        print("stations", m, "max time", best, "maximizers", count, "share", shares[m])
    for m in range(2,8):
        require(shares[m+2] < shares[m], "within parity")
    for m in (3,5,7):
        require(shares[m] < min(shares[m-1],shares[m+1]), "odd dip")


if __name__ == "__main__":
    paths = sys.argv[1:] or [ROOT/"loads.json", ROOT/"schedules.json"]
    for path in paths:
        obj = json.loads(Path(path).read_text())
        (check_loads if isinstance(obj,dict) else check_schedules)(obj)
