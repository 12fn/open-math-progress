import json, sys, time
sys.path.insert(0, "..")
from engine import Board, outcome_zero, reach_check
from construct import build
for e in map(int, sys.argv[1:]):
    t=time.time()
    try:
        rows = json.load(open(f"../cert/e{e}.json"))
        src="cert"
        assert rows == build(e)
    except FileNotFoundError:
        rows = build(e); src="construct"
    b = Board(rows)
    ok, bad = reach_check(b)
    lw, rw, states = outcome_zero(b, e)
    # also check not equal to neighbours: G - u_{e-1} and G - u_{e+1} nonzero
    print(f"e={e} src={src} side={b.n} vac={b.V} X={b.counts['X']} O={b.counts['O']} reach={ok} "
          f"G-u_e: LeftFirstWins={lw} RightFirstWins={rw} -> {'ZERO' if not lw and not rw else 'NONZERO'} states={states} {time.time()-t:.1f}s", flush=True)
