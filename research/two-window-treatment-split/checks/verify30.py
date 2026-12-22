"""Exact checker for Theorem 1 of proof.md. Standard library, rational arithmetic only.

Model: r=(1/20,1/20), gamma=(29/100,29/100), alpha=(9/10,1/1000), beta=alpha/3, nmax=1,
start (1/2,1/2), weights (1,1), Dmax=3, any window length in (0,1/50] day.
Checks, for (N,m)=(2,1) and (30,20):
  * a table of states such that every on/off schedule (each amount 0 or 3, at most m threes)
    stays componentwise above some listed state, one day after another;
  * an upper bound for the even schedule, amount 3m/N in every window;
  * the upper bound is below every listed final total.
The one-day comparison maps are derived in proof.md, section 2.
"""
import json
import os
import sys
from fractions import Fraction as F

W = F(1, 50)
R, G = F(1, 20), F(29, 100)
AL = (F(9, 10), F(1, 1000))
UNIT = 10**7
FINE = 10**15

def require(test, why):
    if not test:
        raise ValueError(why)

def exp_bounds(x, terms=60):
    """Rational lower and upper bounds for e^x, by the series for |x| and a geometric tail."""
    y = abs(F(x))
    require(y < 10, 'exponent range')
    s = t = F(1)
    for k in range(1, terms+1):
        t = t*y/k
        s += t
    lo, hi = s, s+t*F(terms+1, terms+1-y)*y/(terms+1)
    if x < 0:
        lo, hi = 1/hi, 1/lo
    return down(lo), up(hi)

def down(q):
    return F(q.numerator*FINE//q.denominator, FINE)

def up(q):
    return -down(-q)

def loss(alpha, dose):                    # alpha D + beta D^2 with beta=alpha/3
    return alpha*dose+alpha/3*dose**2

def mix(h):                               # bounds for (1-e^{-2 G h})/2
    lo, hi = exp_bounds(-2*G*h)
    return (1-hi)/2, (1-lo)/2

ONE, SHORT = mix(F(1)), mix(1-W)
GROW1, GROWS, GROWW = exp_bounds(R), exp_bounds(R*(1-W)), exp_bounds(R*W)
STAY = exp_bounds(-G*W)[0]
KILL3 = [exp_bounds(-loss(a, F(3)))[0] for a in AL]

def low_day(n, dosed):
    """Componentwise lower bound for the state one day later."""
    if dosed:
        n = [STAY*k*v for k, v in zip(KILL3, n)]
    clo = SHORT[0] if dosed else ONE[0]
    chi = ONE[1]
    s = n[0]+n[1]
    require(0 < s <= 1, 'state range')
    # e^{rh}/(1+(e^{rh}-1)s) increases with e^{rh} when s<=1
    e = GROWS[0] if dosed else GROW1[0]
    q = e/(1+(e-1)*s)
    return [down(q*((1-chi)*n[i]+clo*n[1-i])) for i in (0, 1)]

def high_day(n, dose):
    """Componentwise upper bound for the state one day later."""
    x = G*W
    kill = [exp_bounds(-loss(a, dose))[1] for a in AL]
    n = [GROWW[1]*((kill[i]+x*x/2)*n[i]+x*n[1-i]) for i in (0, 1)]
    s = n[0]+n[1]
    require(0 < s <= 1, 'state range')
    e = GROW1[1]
    q = e/(1+(e-1)*s)
    return [up(q*((1-SHORT[0])*n[i]+ONE[1]*n[1-i])) for i in (0, 1)]

def check(rows, N, m):
    require(type(rows) is list and len(rows) == N+1, 'number of days')
    table = []
    for day, row in enumerate(rows):
        require(type(row) is dict and set(row) == {str(k) for k in range(min(day, m)+1)}, 'dose counts')
        new = {}
        for k, states in row.items():
            require(type(states) is list and states, 'empty list')
            for s in states:
                require(type(s) is list and len(s) == 2 and all(type(v) is int and v > 0 for v in s),
                        'state format')
            new[int(k)] = [[F(v, UNIT) for v in s] for s in states]
        table.append(new)
    require(any(s[0] <= F(1, 2) and s[1] <= F(1, 2) for s in table[0][0]), 'start')
    for day in range(N):
        for k, states in table[day].items():
            for dosed in (0, 1):
                if k+dosed <= m:
                    for n in states:
                        image = low_day(n, dosed)
                        require(any(t[0] <= image[0] and t[1] <= image[1]
                                    for t in table[day+1][k+dosed]),
                                f'N={N}: uncovered step from day {day}, {k} doses, next {3*dosed}')
    lower = min(a+b for states in table[N].values() for a, b in states)
    n = [F(1, 2), F(1, 2)]
    for _ in range(N):
        n = high_day(n, F(3*m, N))
    upper = sum(n)
    require(upper < lower, f'N={N}: no strict gap')
    shown = -(-upper.numerator*UNIT//upper.denominator)          # rounded up to 10^-7
    require(upper*UNIT < shown and lower*UNIT == int(lower*UNIT), 'printed bounds')
    require((shown, int(lower*UNIT)) == {2: (4562476, 5056340), 30: (19640, 22683)}[N], 'stated bounds')
    print(f'N={N}, m={m}: even schedule < {shown/UNIT:.7f}; '
          f'every on/off schedule >= {int(lower*UNIT)/UNIT:.7f}. OK')

def distinct(items):
    require(len(dict(items)) == len(items), 'duplicate key')
    return dict(items)

if __name__ == '__main__':
    with open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificate30.json')) as f:
        data = json.load(f, object_pairs_hook=distinct)
    require(type(data) is dict and set(data) == {'N2', 'N30'}, 'cases')
    check(data['N2'], 2, 1)
    check(data['N30'], 30, 20)
