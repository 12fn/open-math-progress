"""Mutation test: every deliberately corrupted certificate must be rejected, every untouched one accepted.
Usage: python3 mutation_test.py CERT_DIR   (needs python-flint for the orbit part)"""
import sys, json, copy, random, tempfile, os, io, contextlib
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_sos, check_orbit
random.seed(20261222); D = sys.argv[1]; bad = 0; tot = 0
def sos(c):
    with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
        json.dump(c, f); f.flush()
        with contextlib.redirect_stdout(io.StringIO()):
            try: check_sos.check(f.name); return True
            except (ValueError, AssertionError, KeyError): return False
def orb(c, emax):
    with contextlib.redirect_stdout(io.StringIO()):
        try: check_orbit.run_box(c, 50); return True
        except (AssertionError, KeyError, ZeroDivisionError): return False
def expect(name, got, want):
    global bad, tot; tot += 1
    if got != want: bad += 1; print("UNEXPECTED", name, got)
for fn in sorted(os.listdir(D)):
    if not fn.endswith(".json") or fn == "orbit.json": continue
    c = json.load(open(os.path.join(D, fn))); expect(fn, sos(c), True); tiny = Fraction(1, 10**30)
    for trial in range(4):
        m = copy.deepcopy(c); t = random.choice(m["V"]); t[4] = str(Fraction(t[4]) + tiny); expect(fn + " V coefficient", sos(m), False)
        m = copy.deepcopy(c); b = random.choice(m["blocks"]); r = random.choice(b["gram"]); k = random.randrange(len(r)); r[k] = str(Fraction(r[k]) - tiny); expect(fn + " Gram entry", sos(m), False)
    m = copy.deepcopy(c); m["q1"] = str(Fraction(m["q1"]) + tiny); expect(fn + " interval end", sos(m), False)
    m = copy.deepcopy(c); m["blocks"].pop(); expect(fn + " block removed", sos(m), False)
    m = copy.deepcopy(c); m["V"].pop(); expect(fn + " V term removed", sos(m), False)
    m = copy.deepcopy(c); b = m["blocks"][-1]; b["gram"][0][0] = "-1"; expect(fn + " negative diagonal", sos(m), False)
    m = copy.deepcopy(c); b = m["blocks"][-1]; b["basis"][0][0][3] = str(Fraction(b["basis"][0][0][3]) * 2); expect(fn + " basis changed", sos(m), False)
O = json.load(open(os.path.join(D, "orbit.json"))); b0 = O["boxes"][0]
expect("orbit box", orb(b0, None), True)
m = copy.deepcopy(b0); m["coeffs"][0]["a"][0][1] += 0.03; expect("orbit coefficient moved", orb(m, None), False)
m = copy.deepcopy(b0); m["coeffs"][0]["w"] *= 1.05; expect("orbit frequency moved", orb(m, None), False)
m = copy.deepcopy(b0); m["coeffs"][0]["c"][0][1] += 0.02; expect("orbit mean moved", orb(m, None), False)
m = copy.deepcopy(b0); m["eps_mid"] = str(Fraction(m["eps_mid"]) + Fraction(1, 200)); expect("orbit box shifted", orb(m, None), False)
m = copy.deepcopy(b0); m["eps_rad"] = str(Fraction(m["eps_rad"]) * 3); expect("orbit box widened", orb(m, None), False)
print("%d tests, %d unexpected" % (tot, bad)); sys.exit(1 if bad else 0)
