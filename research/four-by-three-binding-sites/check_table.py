"""Divide each entry of Figure 8 of Ren, Martini and Torres by n1! n2!.
By the proposition in larger-sizes.md a mixed volume in that table is a multiple of n1! n2!."""
from math import factorial
figure8 = {(2,2):8, (3,2):72, (4,2):1152, (5,2):28800, (6,2):1036800,
           (3,3):1944, (4,3):162432, (5,3):24624000, (6,3):1349713408, (4,4):52862976}
odd = []
for (a,b),v in figure8.items():
    d = factorial(a)*factorial(b)
    print(f"({a},{b})  {v:>13,} / {d:>5,} = {v//d:,}" + (f" remainder {v%d:,}" if v%d else ""))
    if v%d: odd.append((a,b))
if odd != [(6,3)]: raise SystemExit("FAIL")
print("PASS. Only the (6,3) entry is not a multiple.")
