"""Build a small illustration using the row construction in seed.md."""
import json
from pathlib import Path


def rows(b, j):
    beta = 4*j+1
    cyclic = ("110" + "1110"*j) * (2*j+1)
    d = (b-beta)//2
    period = ""
    for r in range(j+1):
        width = beta if r == j else beta-1
        period += "11"*d + cyclic[:beta+1] + "01"*d + cyclic[beta+1:beta+1+width]
        cyclic = cyclic[beta+1+width:]
    return period


n = 3
b = 4*n-1
seed = "".join("0"*r+"1"*(b-r) for r in range(1,n)).rjust(n*(b+1),"1")
data = dict(n=n, seed=seed, columns=[rows(b,j) for j in range(n)])
Path(__file__).with_name("certificates").joinpath("seed.json").write_text(
    json.dumps(data, indent=2)+"\n")
