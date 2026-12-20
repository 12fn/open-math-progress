#!/usr/bin/env python3
"""cert_k.json -> plain text for check2.c:  line 1: k a N0 ; then one line per n: n followed by 3n colours."""
import sys, json
c=json.load(open(sys.argv[1]))
print(c["k"],c["a"],c["N0"])
for n in sorted(map(int,c["W"])):
    print(n," ".join(str(x) for t in c["W"][str(n)] for x in t))
