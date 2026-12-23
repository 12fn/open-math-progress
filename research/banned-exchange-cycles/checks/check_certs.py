"""Checks every certificate in certificates.json from the definitions. For rest="free" every cycle of the two digraphs that the
certificate does not mention (swaps are always allowed) is tried both ways. Exit code 0 iff everything holds."""
import json, sys, itertools
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
from model import *

def check(c):
    b, a, i = c["before"], c["after"], c["owner"]; n = len(b)
    if len(a) != n or not is_improvement(b, a, i): return "not an improvement of the owner's object"
    ban = {tuple(x) for x in c["banned"]}; allow = {tuple(x) for x in c["allowed"]}
    if ban & allow: return "contradictory statuses"
    cyc = digraph_cycles(b, a); allc = set(cyc)
    if c["rest"] == "free":
        if not (ban | allow) <= allc: return "mentions a cycle that does not occur"
        if any(len(x) == 2 for x in ban): return "bans a swap"
        free = [x for x in cyc if len(x) > 2 and x not in ban and x not in allow]
    else: free = []
    for bits in itertools.product((False, True), repeat=len(free)):
        st = dict(zip(free, bits))
        def legal(x):
            if x in ban: return False
            if x in allow: return True
            if c["rest"] == "allowed": return True
            if c["rest"] == "banned": return False
            return st.get(x, True)          # only swaps reach the default
        C1, C2 = core(b, legal), core(a, legal)
        if not C1 or not C2: return "empty core"
        r1 = [rank(b, i, z[i]) for z in C1]; r2 = [rank(a, i, z[i]) for z in C2]
        if c["kind"] == "unique" and not (len(C1) == len(C2) == 1 and r2[0] > r1[0]): return f"not a unique-core failure {C1} {C2}"
        if c["kind"] == "best" and not min(r2) > min(r1): return "best does not fall"
        if c["kind"] == "worst" and not max(r2) > max(r1): return "worst does not fall"
        if "show" in sys.argv and not any(bits): print("   core before", C1, "after", C2)
    return None

if __name__ == "__main__":
    bad = k = 0
    for c in json.load(open("certificates.json")):
        e = check(c); print("OK  " if e is None else "FAIL", c["name"], e or ""); bad += e is not None; k += 1
    assert k == 19, "certificates are missing"
    sys.exit(bad > 0)
