import json
from gasket_rec import exact_stages
c = json.load(open("../checks/certificate.json"))
rows = c["rows"] if isinstance(c, dict) and "rows" in c else c
n_ok = n = 0
for row in rows:
    d, m, v = row["d"], row["m"], row["counts"] if "counts" in row else row["v"]
    mine = exact_stages(d, m)[m]
    n += 1; n_ok += (mine == v)
    if mine != v: print("MISMATCH", d, m)
print(f"{n_ok}/{n} certificate rows match my exact recursion")
