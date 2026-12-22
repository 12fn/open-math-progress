"""Standalone exact checker. Input is a JSON array of rational CTMDP witnesses."""
import json
import sys
from fractions import Fraction
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def check(row):
    n, c = row['n'], Fraction(row['c'])
    g = Fraction(row['gain'])
    v = {tuple(map(int, key.split(','))): Fraction(val) for key,val in row['bias'].items()}
    # Enumerate separate transitions for the selected channel and other channels.
    # State (j,x) counts j good channels in total and x in the selected position.
    down = Fraction(3,2)
    states = {(other+x,x) for other in range(n) for x in (0,1)}
    require(v.keys() == states, "state coverage")
    events = {}
    for j,x in states:
        good, bad = j-x, n-1-(j-x)
        moves = [(down if x else 1, (j+1-2*x,1-x))]
        if bad:
            moves.append((bad, (j+1,x)))
        if good:
            moves.append((good*down,(j-1,x)))
        events[j,x] = moves
        drift = sum(rate*(v[t]-v[j,x]) for rate,t in moves)
        require(x+drift <= g, "waiting violates bound")
        for y,count in enumerate((bad,good)):
            if count:
                require(v[j,y]-c <= v[j,x], "switch violates bound")
        if c < Fraction(2,5) and x == 0 and j > 0:
            require(v[j,1]-c == v[j,0], "aggressive action fails equality")
        else:
            require(x+drift == g, "prescribed wait fails equality")
    # Regulated aggressive chain at natural epochs. Solve its level balances
    # by adjacent flows, verify complete stationarity, mark paid transitions.
    levels = [(j,int(j>0)) for j in range(n+1)]
    def rate_from_to(i,j):
        return sum(lam for lam,(k,_) in events[levels[i]] if k==j)
    mass = [Fraction(1)]
    for j in range(n):
        mass.append(mass[-1]*rate_from_to(j,j+1)/rate_from_to(j+1,j))
    flux = [Fraction(0)]*(n+1)
    switches = Fraction(0)
    for j,s in enumerate(levels):
        for rate,(k,y) in events[s]:
            amount = mass[j]*rate
            flux[k] += amount
            flux[j] -= amount
            if y != levels[k][1]:
                switches += amount
    require(not any(flux), "stationarity")
    require(switches/sum(mass) == Fraction(row['aggressive_rate']), "switch count")
    if n == 3:
        require(switches/sum(mass) == Fraction(24,25), "three-channel rate")
    return n,c


def main(path):
    rows = json.loads(path.read_text())
    cases = [check(row) for row in rows]
    expected = {(n,Fraction(i,5)) for n in [2,3,10,30,100] for i in [1,2,3]}
    require(len(cases)==len(expected) and set(cases)==expected, "case coverage")
    print("PASS: 15 exact full-observation certificates, n=3 aggressive rate 24/25")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("full.json"))
