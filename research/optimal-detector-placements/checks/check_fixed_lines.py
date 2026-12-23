"""Exact checker: with only ONE of P_D, P_F allowed to vary, unique optimal placements can still be incomparable
(M=13 at one P_D, M=16 at one P_F).  All N>=M.  Standard library only.  usage: check_fixed_lines.py certificates/fixed_lines.json"""
import sys, json
from fractions import Fraction as Q
from check_all_M import partitions, correct, incomparable
ok=True
for c in json.load(open(sys.argv[1])):
    M=c["M"]; P=list(partitions(M,M)); a,b=c["points"]; good=c["fixed"] in("PD","PF") and a[c["fixed"]]==b[c["fixed"]]; leads=[]
    for p in (a,b):
        f,d,v=Q(p["PF"]),Q(p["PD"]),tuple(p["best"]); good&=0<f<d<=1 and v in P and len(v)<M
        # all placements get an empty site (N>M); this is the largest possible value of 1^M, so N=M is covered too
        x=correct(v,f,d,True); leads.append(x-max(correct(w,f,d,True) for w in P if w!=v)); good&=leads[-1]>0
    good&=incomparable(tuple(a["best"]),tuple(b["best"])); ok&=good
    print(f"M={M}, fixed {c['fixed']}={a[c['fixed']]}: {a['best']} and {b['best']}, leads {[float(x) for x in leads]}:","ok" if good else "FAILS")
print("VERIFIED" if ok else "REJECTED"); sys.exit(not ok)
