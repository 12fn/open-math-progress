"""Regenerate small certificates and check the public iterator."""
import json
from fractions import Fraction as Q
from itertools import islice

from schedule import approximate, finite_plan, fluid_plan

plans = [finite_plan(1, 3, 1), finite_plan(2, 6, 3), finite_plan(3, 7, 3),
         finite_plan(4, 5, 4), fluid_plan(2, 6), fluid_plan(3, 7),
         fluid_plan(5, 6), fluid_plan(3, 7, 4)]
for m, e, method in [(1, 1, "finite"), (2, 1, "rounded"), (3, Q(1, 2), "fluid")]:
    p = approximate(m, e, method)
    assert p.upper - p.lower <= e
    plans.append(p)
for p in plans:
    n = p.k + 3 * p.period_length
    assert list(islice(p.labels(), n)) == list(p.source[:p.k]) + 3 * p.record()["period"]
print(json.dumps([p.record() for p in plans], indent=1))
