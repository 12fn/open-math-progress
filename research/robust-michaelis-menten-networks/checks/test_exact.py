"""Regression checks. With --small also compare certificates on all tiny simple graphs."""
from itertools import product
from copy import deepcopy
import json
import sys
import check
import decide


def require(test):
    if not test:
        raise AssertionError


def example(n, support, edges, mean, second):
    graph = dict(n=n, support=support, edges=edges)
    cert = decide.solve(graph)
    check.verify(graph, cert)
    require((cert["mean_t"],cert["second_t"]) == (mean,second))


def tests():
    with open("witness.json", encoding="utf8") as source:
        g = json.load(source)
    with open("witness.cert.json", encoding="utf8") as data:
        c = json.load(data)
    require(c == decide.solve(g))
    check.verify(g, c)
    require(c["trees"] == [0,1] and c["visible"] == [4,3] and c["pairs"] == [16,24,14,2])
    for field, val in c.items():
        for i in range(len(val) if isinstance(val,list) else 1):
            bad = deepcopy(c)
            if isinstance(val,list):
                bad[field][i] += 1
            else:
                bad[field] = not val
            try:
                check.verify(g,bad)
            except ValueError:
                continue
            raise AssertionError("mutation accepted")
    example(4,[1],[(i,j,1-a) for i,j,a in g["edges"]],[0,1],[0,1,2,3])
    example(4,[1,2],g["edges"],[-1,0,1],[-2,-1,0,1,2])
    example(2,[1],[(1,2,1),(2,1,0),(2,0,0)],[0,1],[0,1,2])
    example(2,[1],[(1,2,1),(2,1,0),(2,0,1)],[1,2],[2,3,4])
    example(2,[1],[(1,2,1),(1,2,0),(2,0,0)],None,None)
    example(5,[1,3],[(1,0,1),(2,2,0),(3,0,0),(3,0,0),(4,5,1)],[0,1],[0,2])
    example(1,[1],[(1,0,0),(1,0,1)],None,None)
    # A tuned mean can hide unequal tree degrees at unit constants.
    example(3,[1],[(1,2,0),(2,1,0),(1,3,1),(2,3,1),(3,0,0)],None,None)
    print("exact fixtures and mutation checks passed")


def exhaustive(n):
    positions = [(i,j) for i in range(1,n+1) for j in range(n+1) if j != i]
    total = finite = full = robust = joint = positive = strict_joint = 0
    for flags in product((-1,0,1),repeat=len(positions)):
        edges = [(i,j,a) for (i,j),a in zip(positions,flags) if a >= 0]
        g = dict(n=n,support=[1],edges=edges)
        total += 1
        try:
            cert = decide.solve(g)
        except ValueError as err:
            if str(err) != "reachable trap without release":
                raise
            try:
                check.verify(g,{})
            except ValueError as rejected:
                require(str(rejected) == "no finite turnover")
            else:
                raise AssertionError("trap passed")
            continue
        check.verify(g,cert)
        finite += 1
        if len(cert["states"]) == n:
            full += 1
            robust += cert["robust_mean"]
            positive += cert["both_positive"]
            joint += cert["joint"]
            strict_joint += cert["joint"] and cert["both_positive"]
    require(total == 3**(n*n))
    print(n,total,finite,full,robust,joint,positive,strict_joint,flush=True)


if __name__ == "__main__":
    tests()
    if "--small" in sys.argv:
        print("n total finite full robust joint positive positive_joint")
        for size in (1,2,3):
            exhaustive(size)

