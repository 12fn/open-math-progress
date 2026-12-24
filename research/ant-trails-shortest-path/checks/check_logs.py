"""Reads what hunt.cpp prints and asserts what the page says about it. usage: check_logs.py KIND < output
const RUNS: every run ends above 0.999.   mult RUNS: at least 99.5 percent do, and in the others the share never falls between stages.
add RUNS / dag RUNS: every run whose share fell at some stage is on a network with a directed cycle / without one; prints which.
cyclic / acyclic: the output of followup.sh. A share that is still falling counts as open, not as a trap and not as agreement."""
import re, sys
if not __debug__: sys.exit("refuses to run under -O")
kind=sys.argv[1]; txt=sys.stdin.read(); assert "nan" not in txt.lower() and "inf" not in txt.lower()
tot=[list(map(int,m)) for m in re.findall(r"^mode \w+ seed \d+ runs (\d+) converged (\d+) by stage:[ \d]* unconverged (\d+) \(lossless cycles in (\d+)\)$",txt,re.M)]
assert tot and all(a==b+c for a,b,c,_ in tot),tot
runs,conv,open_,cyc=map(sum,zip(*tot))
drops=[(int(c),int(r),int(s),float(a),float(b)) for c,r,s,a,b in re.findall(r"^DROP cyc=(\d) r=(\d+) stage (\d+) (\S+) -> (\S+)$",txt,re.M)]; assert len(drops)==txt.count("DROP")
who=sorted({d[1] for d in drops})
if kind in("const","mult","add","dag"):
    assert runs==int(sys.argv[2]),runs
    print("runs",runs,"above 0.999 at the end",conv,"not yet",open_,"runs with a fall between stages",len(who),who if who else "")
    if kind=="const": assert conv==runs and not drops
    if kind=="mult": assert conv>=.995*runs and not drops
    if kind=="add": assert cyc>runs/4 and all(d[0]==1 for d in drops)
    if kind=="dag": assert cyc==0
elif kind in("cyclic","acyclic"):
    assert runs==len(tot)==(13 if kind=="cyclic" else 8); G=re.findall(r"^UN r=(\d+) ",txt,re.M); done=set(map(int,G)); assert len(done)==runs
    tiny=sorted({d[1] for d in drops if d[4]<1e-100}); last=sorted({d[1] for d in drops if d[2]==4}-set(tiny)); up=sorted(done-set(tiny)-set(last))
    for r in last:       # still falling, but more and more slowly: smaller loss (as a factor) in the last stage than before
        q=[a/b for c,x,s,a,b in drops if x==r]; assert q[-1]<q[-2],(r,q)
    print("3e7 steps: collapsed",tiny,"still falling, ever more slowly",last,"no longer falling",up)
    assert (len(tiny),len(last),len(up))==((2,3,8) if kind=="cyclic" else (0,0,8))
else: sys.exit("unknown kind")
print("ALL OK")
