"""One more row for the table of Theorem B (see CONJECTURES.md):
4 <= beta <= 6, 0 <= m <= 23/4, a = c = 1/2, rho = rho_2.
It uses the functions of second_reading.py and exact fractions only."""
from second_reading import *

lam, th, conds = derive()
assert compare(lam, th, conds) is not False
result = cell_check('extra', th, conds, (4, 6, 0, Q(23, 4), Q(1, 2), Q(1, 2), r2))
print('extra row, m <= 23/4:', result)
raise SystemExit(0 if result is True else 1)
