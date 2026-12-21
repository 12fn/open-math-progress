"""Independent count DP, local derivative intervals and negative controls.
Uses the interval primitives of certify.py. See proof.md §9.
"""
import json
from copy import deepcopy
import certify as cert
from certify import num, expminus, Interval, require


def masses(t, k):
    require(t.lo >= 0, "rate")
    a = [expminus(t)]
    for i in range(1, k):
        a.append((a[-1]*t).div(i))
    return a


def forward(k, times):
    # Keep path masses below k-1 only. All others have T=k.
    work = [num(1)] + [num(0)]*(k-2)
    d, before, pmf, failures = {}, {}, {}, {}
    B, D = num(k), num(k+1)
    for j in range(1, k):
        rate = times[j]-times[j-1]
        pmf[j] = masses(rate, k)
        d[j] = sum((p.scale(k-i) for i, p in enumerate(masses(times[j], k))), num(0))
        before[j] = work
        work = [sum((work[i]*pmf[j][z-i] for i in range(j-1, z+1)), num(0))
                for z in range(k-1)]
        failures[j] = work[j-1]
        work[j-1] = num(0)
        B = B - failures[j].scale(k-j)
        D = D - failures[j]*d[j]
    return B, D, before, pmf, d, failures


def derivatives(k, times, rho, dp):
    B, D, before, pmf, d, failures = dp
    resid = B-rho*D
    require(resid.lo <= 0 <= resid.hi, "root")
    future = [num(k)]*k
    out = []
    for j in range(k-1, 0, -1):
        value = [num(j)+rho*d[j] if z < j else future[z] for z in range(k)]
        rate = times[j]-times[j-1]
        # Other blocks through l, omitting j. Avoid dependency at l=j.
        other = [num(0)]*k
        for l in range(j, k):
            law = masses(times[j-1] if l == j else times[l]-rate, k)
            for i, mass in enumerate(law):
                other[i] = other[i] + failures[l]*mass
        drift = num(0)
        for i in range(k):
            path = sum((before[j][z]*(value[z+i+1]-value[z+i])
                        for z in range(j-1, k-1-i)), num(0))
            offline = sum(other[:k-i], num(0))
            drift = drift + pmf[j][i]*(path-rho*offline)
            if i < k-j-1:
                require(drift.lo > 0, ("proper prefix", k, j, i))
                require(D.lo > 0, "denominator")
                out.append(Interval(drift.lo*cert.Q//D.hi,
                                    -((-drift.hi*cert.Q)//D.lo)))
        require(drift.lo <= 0 <= drift.hi, ("common shift", k, j))
        future = [num(k)+sum((pmf[j][i]*(value[z+i]-num(k))
                             for i in range(k-1-z)), num(0)) for z in range(k)]
    return out


def check(row):
    cert.verify(row)
    k, digits, a, precision, left, right = row
    # Re-enclose time brackets at a smaller scale for the direct calculations.
    digits_kept = min(precision, digits+24)
    step = 10**(precision-digits_kept)
    left, right = ([[lo//step, -((-hi)//step)] for lo, hi in side]
                   for side in (left, right))
    precision = digits_kept
    cert.Q = 10**precision
    for b, side in [(a, left), (a+1, right)]:
        times = [num(0)] + [Interval(lo, hi) for lo, hi in reversed(side)]
        B, D, *_ = forward(k, times)
        residual = B.scale(10**digits)-D.scale(b)
        require(residual.lo > 0 if b == a else residual.hi < 0, ("direct", k, b))
    # The deadlines decrease in C, so these enclose the sharp point.
    times = [num(0)] + [Interval(lo, hi) for (lo, _), (_, hi)
                        in zip(reversed(left), reversed(right))]
    increments = [x-y for x,y in zip(times[1:], times)]
    require(all(x.hi < increments[-1].lo for x in increments[:-1]), ("largest last", k))
    rho = Interval(a*cert.Q//10**digits, -((-(a+1)*cert.Q)//10**digits))
    vals = derivatives(k, times, rho, forward(k, times))
    require(len(vals) == (k-2)*(k-1)//2, "prefix count")
    if vals:
        # Print outward decimal bounds, using integer endpoints.
        bot = min(x.lo for x in vals)
        top = min(x.hi for x in vals)
        places = precision-len(str(bot))+6
        lo = bot*10**places//cert.Q
        hi = -((-top*10**places)//cert.Q)
        print(f"k={k}  {len(vals)} positive prefixes  minimum ratio derivative in [{lo},{hi}] x 10^-{places}")
        return len(vals)
    return 0


def negative_controls(row):
    for i in range(6):
        bad = deepcopy(row)
        if i == 0:
            bad[2] += 1
        elif i == 1:
            bad[4][0][1] = bad[4][0][0] - 1
        elif i == 2:
            bad[4].pop()
        elif i == 3:
            bad[5].reverse()
        elif i == 4:
            bad[5][-1] = [x//2 for x in bad[5][-1]]
        else:
            bad[4], bad[5] = bad[5], bad[4]
        try:
            cert.verify(bad)
        except ValueError:
            continue
        raise RuntimeError(("accepted altered record", i))
    print("6 altered records rejected")


if __name__ == "__main__":
    with open("thresholds.json") as file:
        rows = json.load(file)
    negative_controls(next(r for r in rows if r[0] == 4))
    print(sum(check(row) for row in rows), "proper prefixes, all direct checks passed")
