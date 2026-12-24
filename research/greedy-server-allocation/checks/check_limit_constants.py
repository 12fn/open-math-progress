"""Constants of Theorem D, exact.
(i)  L_3(171/70) > L_4(19/6), and the light centre gains more than a heavy one at the limit load t = 27/35.
(ii) B_s/A_s is nondecreasing for A = f_{a+1}*f_3, B = f_a*f_4, a = 1, 2 (equal workloads): term by term for s <= 60,
     then for all s from the closed forms.  (Also a case of Theorem F.)
L_c(a) is the mean number in an open M/M/c queue with offered load a < c.  Every printed number is asserted."""
import sys
from fractions import Fraction as F
from math import factorial as fac
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")

def L(a, c):                  # by the queue-length formula
    s = sum(a**j / F(fac(j)) for j in range(c)); p = a**c / F(fac(c)) * c / (c - a)
    return a + p / (s + p) * a / (c - a)

def f(c, S):
    v = [F(1)]
    for n in range(1, S + 1): v.append(v[-1] / min(n, c))
    return v

def L_sum(a, c):              # by direct summation with the exact geometric tail
    w = f(c, c); r = a / c; head = sum(w[j] * a**j for j in range(c)); last = w[c] * a**c
    return (sum(j * w[j] * a**j for j in range(c)) + last * (c / (1 - r) + r / (1 - r)**2)) / (head + last / (1 - r))

R, t = F(19, 6), F(27, 35)
assert R * t == F(171, 70)
used = 0
for a, c in ((R * t, 3), (R * t, 4), (R, 4), (t, 1), (t, 2)):
    assert L(a, c) == L_sum(a, c); used += 1
assert used == 5
nu, top = L(R * t, 3), L(R, 4); light, heavy = L(t, 1) - L(t, 2), L(R * t, 3) - L(R * t, 4)
assert nu > top and light > heavy
shown = ["%.7f" % x for x in (nu, top, light, heavy)] + ["%.4e" % (light - heavy)]
assert shown == ["5.3831227", "5.3764237", "2.4687425", "2.4682278", "5.1466e-04"], shown
print("nu = L_3(171/70) =", shown[0], "> L_4(19/6) =", shown[1])
print("gain of the light centre", shown[2], "> gain of a heavy one", shown[3], ", difference", shown[4])
assert 3 / R == F(18, 19)

S, s0 = 60, 8
def conv(x, y): return [sum(x[i] * y[s - i] for i in range(s + 1)) for s in range(S + 1)]
def two(seq, r1, r2):         # seq = u r1^s + v r2^s from s0 on
    d = r1**s0 * r2**(s0 + 1) - r1**(s0 + 1) * r2**s0
    u = (seq[s0] * r2**(s0 + 1) - seq[s0 + 1] * r2**s0) / d; v = (r1**s0 * seq[s0 + 1] - r1**(s0 + 1) * seq[s0]) / d
    assert all(seq[s] == u * r1**s + v * r2**s for s in range(s0, S + 1)); return u, v
branch = []
for a, printed in ((1, ("1.0000", "0.5085")), (2, ("0.5000", "0.3825"))):
    A = conv(f(a + 1, S), f(3, S)); B = conv(f(a, S), f(4, S)); r = [y / x for x, y in zip(A, B)]
    assert len(r) == S + 1 and all(x <= y for x, y in zip(r, r[1:])) and r[0] < r[-1]
    two(B, F(1, a), F(1, 4))                              # poles a and 4; the numerators have degree at most 4 < 8
    inf_B = min(B[s0 + 1] / B[s0], F(1, a))               # B_{s+1}/B_s is monotone with limit 1/a
    if a == 1:
        two(A, F(1, 2), F(1, 3)); sup_A = max(A[s0 + 1] / A[s0], F(1, 2)); branch.append("two poles")
    else:                                                 # double pole at 3
        al = A[s0 + 1] * 3**(s0 + 1) - A[s0] * 3**s0
        assert al > 0 and all(A[s] * 3**s == A[s0] * 3**s0 + al * (s - s0) for s in range(s0, S + 1))
        sup_A = A[s0 + 1] / A[s0]; branch.append("double pole")           # A_{s+1}/A_s decreases
    assert inf_B >= sup_A and ("%.4f" % inf_B, "%.4f" % sup_A) == printed, (float(inf_B), float(sup_A))
    print("a =", a, ": smallest ratio of B", printed[0], ">= largest ratio of A", printed[1], "for s >=", s0)
assert branch == ["two poles", "double pole"]
print("CHECK PASSED")
