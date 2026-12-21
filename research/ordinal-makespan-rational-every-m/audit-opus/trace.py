"""Per-stage trace of exact.py's search: B_h, #winners, #vertices, success, time."""
import sys, time
sys.path.insert(0, "..")
import exact
from base.schedule import vertices

m = int(sys.argv[1]); hmax = int(sys.argv[2])
for h in range(1, hmax+1):
    t0 = time.time()
    V = vertices(m, h)
    t1 = time.time()
    tests = V; residual = [m-sum(p) for p in tests]
    r, winners = exact.lower(m, h, (), tests, residual)
    t2 = time.time()
    plan = exact.stage(m, h)
    t3 = time.time()
    print(f"m={m} h={h} verts={len(V)} B_h={r} ({float(r):.5f}) winners={len(winners)} "
          f"success={plan is not None} tV={t1-t0:.1f}s tLower={t2-t1:.1f}s tStage={t3-t2:.1f}s", flush=True)
    if plan is not None:
        print("PLAN", plan.record(), flush=True); break
