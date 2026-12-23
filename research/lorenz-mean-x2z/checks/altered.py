"""Altered certificates that must be rejected.  Usage: python3 altered.py [CERT_DIR]
Part 1 uses the standard library.  Part 2 needs numpy and python-flint and is skipped without them."""
import sys, os, json, copy, tempfile, io, contextlib
from fractions import Fraction
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
D = sys.argv[1] if len(sys.argv) > 1 else os.path.join(H, "cert")
import check_sos
TINY = Fraction(1, 10**30)

def sos_accepts(c):
    with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
        json.dump(c, f); f.flush()
        try:
            with contextlib.redirect_stdout(io.StringIO()): check_sos.check(f.name)
            return True, ""
        except ValueError as ex: return False, str(ex)

def must_fail(name, result):
    if result[0]: sys.exit("WRONGLY ACCEPTED: " + name)
    print("rejected as it should be: %s (%s)" % (name, result[1]))

c = json.load(open(os.path.join(D, "A.json")))
if not sos_accepts(c)[0]: sys.exit("the unaltered file A.json was rejected")
m = copy.deepcopy(c); m["V"][0][-1] = str(Fraction(m["V"][0][-1]) + TINY); must_fail("A.json, one coefficient of V changed by 1e-30", sos_accepts(m))
m = copy.deepcopy(c); g = m["blocks"][0]["gram"]; g[0][0] = str(Fraction(g[0][0]) - TINY); must_fail("A.json, one matrix entry changed by 1e-30", sos_accepts(m))
m = copy.deepcopy(c); m["q1"] = str(Fraction(m["q1"]) + TINY); must_fail("A.json, interval longer by 1e-30", sos_accepts(m))
m = copy.deepcopy(c); m["blocks"][-1]["gram"][0][0] = "-1"; must_fail("A.json, matrix not positive definite", sos_accepts(m))
try:
    import numpy, flint, check_orbit
except ImportError as ex:
    print("SKIPPED: altered orbit boxes (%s)" % ex); sys.exit(0)

def orbit_accepts(b, K):
    try:
        with contextlib.redirect_stdout(io.StringIO()): check_orbit.run_box(b, K)
        return True, ""
    except AssertionError: return False, "an inequality fails"

O = json.load(open(os.path.join(D, "orbit.json"))); b = O["boxes"][0]
if not orbit_accepts(b, O["K"])[0]: sys.exit("the unaltered orbit box was rejected")
m = copy.deepcopy(b); m["eps_rad"] = str(Fraction(m["eps_rad"]) * 3); must_fail("orbit box next to the threshold, three times as wide", orbit_accepts(m, O["K"]))
m = copy.deepcopy(b); m["coeffs"][0]["w"] *= 1.001; must_fail("orbit box, frequency off by 0.1 percent", orbit_accepts(m, O["K"]))
