"""Compare the generator and independent verifier on a small rectangular grid."""
from schedule import approximate, finite_plan, fluid_plan, vertices
from verify import audit, tests

checks = 0
for m in range(1, 5):
    for h in range(1, 7):
        assert vertices(m, h) == tests(m, h)
        audit(fluid_plan(m, h).record())
        for k in range(1, h):
            audit(finite_plan(m, h, k).record())
        checks += h
print("24 vertex sets agree,", checks, "plans checked")
# Larger finite example. Check the advertised width and public API.
plan = approximate(2, 1, "finite")
assert len(plan.source) == 24 and plan.upper - plan.lower <= 1
