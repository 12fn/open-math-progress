"""The two-compartment example for the convention on outputs (section 1 of proof.md).  Exact, standard library only.

Compartments 1 and 2, no flows, input 1, outputs 1 and 2, leak at 1 only.  No input reaches output 2.
With leaks a1, a2 the equations are y1' + a1 y1 = u1 and, by the convention of proof.md, y2' + a2 y2 = 0.
The 2022 paper has no equation for output 2.
 proof.md's map          (a1, a2):  d(V) = 2, d({1}) = 1.  Leak set {1} loses dimension, and Theorem 1's test says so.
 map without output 2     a1     :  d(V) = 1, d({1}) = 1.  Nothing is lost.  After deleting output 2, Theorem 1's test says so.
With --altered output 2 is not deleted before Theorem 1 is applied to the paper's map.  This must be reported as wrong.
"""
import sys


def rank(rows):
    """Rank of a matrix with entries 0, 1, each row a unit vector or zero."""
    return len({r for r in rows if any(r)})


altered = sys.argv[1:] == ['--altered']
if sys.argv[1:] and not altered:
    sys.exit('usage: convention.py [--altered]')


def test_of_theorem_1(vertices, dc, leaks):
    """A is diagonal with generic entries.  (dA)_v = d_v A_vv = 0 gives d_v = 0 for v without a leak, d_v = 1 may be taken otherwise.
    The leak set keeps the dimension if and only if the covectors (d_v at place (v, v)) are independent modulo the rows of dc."""
    d = {v: int(v in leaks) for v in vertices}
    free = [v for v in vertices if v not in leaks]
    new = [tuple(d[v] if w == v else 0 for w in vertices) for v in free]
    return rank(dc + new) - rank(dc) == len(free)


both = [(1, 0), (0, 1)]                      # rows of dc in the coordinates (A_11, A_22), outputs 1 and 2 listed
paper = [(1, 0)]                             # output 2 has no equation
d_all = rank(both), rank(paper)
d_one = rank([(r[0],) for r in both]), rank([(r[0],) for r in paper])
assert d_all == (2, 1) and d_one == (1, 1)
print('map of proof.md:  d(V) = 2, d({1}) = 1')
print("the paper's map:  d(V) = 1, d({1}) = 1")
says = test_of_theorem_1((1, 2), both, {1})
assert says is False
print('Theorem 1 for the map of proof.md: kept =', says, ' (right)')
if altered:
    truth = d_all[1] == d_one[1]
    print("Theorem 1 read as a statement about the paper's map, output 2 not deleted: kept =", says, ' truth =', truth)
    if says != truth:
        print('FAIL: Theorem 1 is false for the paper\'s map without the convention')
        sys.exit(1)
else:
    # delete output 2, then keep only compartments with a path to an output: compartment 1 alone, leak at 1
    says = test_of_theorem_1((1,), [(1,)], {1})
    assert says is True
    print("Theorem 1 for the paper's map after deleting output 2: kept =", says, ' (right)')
    print('OK: convention')
