"""Negative tests. Each damaged certificate must fail for its intended reason."""
from copy import deepcopy
from fractions import Fraction
import json
from check import check

with open("certificate.json") as f:
    original = json.load(f)
check(original)


def reject(reason, damage):
    c = deepcopy(original)
    damage(c)
    try:
        check(c)
    except ValueError as exc:
        if str(exc) != reason:
            raise
        print("Rejected:", reason)
    else:
        raise RuntimeError("corruption accepted: " + reason)


for field in ["percent","D","A","full","cut","endpoint"]:
    reject(field, lambda c: c.update({field:str(Fraction(c[field])+Fraction(1,10**18))}))
reject("inverse CDF", lambda c: c["cases"][8].update(angle=[
    str(Fraction(q)+Fraction(1,10000)) for q in c["cases"][8]["angle"]]))
reject("endpoint enclosure",lambda c: c["cases"][0].update(angle=c["cases"][1]["angle"]))
reject("output error",lambda c: c["cases"][7].update(coefficients=c["cases"][6]["coefficients"]))
reject("minimum",lambda c: c["cases"][8].update(coefficients=[
    v.hex() for v in (0.375,-4/3,1.0)]))
