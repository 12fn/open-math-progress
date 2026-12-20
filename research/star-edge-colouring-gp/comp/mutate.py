#!/usr/bin/env python3
"""Mutation test: change ONE colour of the certificate (every edge of every word, every other colour) and
confirm that both checkers reject.  A single recolouring of a valid certificate need not be invalid in
principle, so we report the count of surviving mutants (expected: 0 here, and we assert that both checkers
agree on every mutant)."""
import sys, json, copy, subprocess
import check1
cert=json.load(open(sys.argv[1])); k=cert["k"]
def c2(c):
    lines=[f'{c["k"]} {c["a"]} {c["N0"]}']+[f'{n} '+" ".join(str(x) for t in c["W"][str(n)] for x in t) for n in sorted(map(int,c["W"]))]
    r=subprocess.run(["./check2"],input="\n".join(lines)+"\n",capture_output=True,text=True)
    return r.returncode==0
assert check1.check(cert)=="OK" and c2(cert)
tot=surv1=surv2=dis=0
for n in sorted(map(int,cert["W"])):
    for i in range(n):
        for t in range(3):
            old=cert["W"][str(n)][i][t]
            for c in range(5):
                if c==old: continue
                cert["W"][str(n)][i][t]=c
                a1=check1.check(cert)=="OK"; a2=c2(cert)
                tot+=1; surv1+=a1; surv2+=a2; dis+=(a1!=a2)
            cert["W"][str(n)][i][t]=old
# structural mutants
for desc,f in (("drop last letter of W[N0]",lambda c:c["W"][str(c["N0"])].pop()),
               ("colour 5",lambda c:c["W"][str(c["a"])][0].__setitem__(0,5)),
               ("swap two letters of W[N0+1]",lambda c:c["W"][str(c["N0"]+1)].reverse())):
    c=copy.deepcopy(cert); f(c); a1=check1.check(c)=="OK"; a2=c2(c); tot+=1; surv1+=a1; surv2+=a2; dis+=(a1!=a2)
print(f"mutation test k={k}: {tot} mutants; accepted by check1: {surv1}; accepted by check2: {surv2}; disagreements: {dis}")
sys.exit(0 if dis==0 else 1)
