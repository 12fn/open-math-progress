"""The small examples of README.md, in floating point (illustration, not part of a proof).

For each network: the positive eigenvector of length 1, its root score,
C = sum over all vertices of (root score - score), and D = sqrt(2)*C.
"""
from math import sqrt


def scores(m, events):
    """events is a list of sets of people; person 0 is the root. Power iteration on M M^T."""
    x = [1.0]*m
    for _ in range(5000):
        col = [sum(x[i] for i in e) for e in events]
        y = [sum(c for c, e in zip(col, events) if i in e) for i in range(m)]
        r = sqrt(sum(v*v for v in y))
        x = [v/r for v in y]
    lam = sqrt(r)
    # people and events each carry half of the squared length
    people = [v/sqrt(2) for v in x]
    ev = [sum(people[i] for i in e)/lam for e in events]
    assert abs(sum(v*v for v in people+ev)-1) < 1e-12
    return people, ev


def show(name, m, events):
    people, ev = scores(m, events)
    C = (m+len(events))*people[0]-sum(people)-sum(ev)
    print(name)
    print("   people", " ".join("%.4f" % v for v in people),
          "  all scores add to %.4f" % (sum(people)+sum(ev)),
          "  C %.6f  D %.6f" % (C, sqrt(2)*C))
    return C


W = show("(3,12) best network, chain 0-1-2, degrees 8 2 4", 3,
         [{0}]*7 + [{0, 1}, {1, 2}] + [{2}]*3)
H = show("(3,12) balanced tree", 3, [{0}]*10 + [{0, 1}, {0, 2}])
T = show("(3,12) tree of the earlier page", 3, [{0}]*10 + [{0, 1}, {1, 2}])
assert W > T > H

# Two trees on 20 vertices: the star, and the star with one edge subdivided.
star = show("20 vertices, star", 1, [{0}]*19)
sub = show("20 vertices, star with one subdivided edge", 2, [{0}]*17 + [{0, 1}])
assert abs(star-(19-sqrt(19))/sqrt(2)) < 1e-9
assert sub > star + 0.018
print("examples agree with README.md")
