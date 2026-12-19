"""Produce the numerical predictions from the proved formulas."""
from math import comb

print("n,downright,lctr,downright_winners,lctr_winners")
for n in range(1, 14):
    c = comb(2 * n, n)
    print(n, c - 1, 2*c - 1, 1, 1, sep=",")
