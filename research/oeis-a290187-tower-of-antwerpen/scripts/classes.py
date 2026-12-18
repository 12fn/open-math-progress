# human-readable table of the closed forms, one representative per value class
from fractions import Fraction as Fr
from model import *
from phi import read_types
T = {t[0]: t for t in read_types("../data/types1.txt")}
def nm(s):
    t = T[s]
    return s if not t[1] else "T[%s]" % arr_name(t[1][0])
cl = {}
for line in open("../data/forms.txt"):
    if line.startswith("#"): continue
    s, t, a, b, c = line.split(); cl.setdefault((Fr(a), Fr(b), Fr(c)), []).append((s, t))
for f, ks in sorted(cl.items()):
    print("%5s*2^m %+d*m %+d : %3d pairs, e.g. %s" % (f[0], f[1], f[2], len(ks), ";  ".join("%s -> %s" % (nm(s), nm(t)) for s, t in ks[:3])))
