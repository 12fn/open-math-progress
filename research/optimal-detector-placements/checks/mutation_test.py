"""Shows that both checkers reject corrupted certificates, and cross-checks the polynomials and Lemma A by brute force.
usage: mutation_test.py       (needs certificates/)"""
import copy, json, random, io, contextlib
from fractions import Fraction as Q
import check_small_M as S, check_all_M as A
random.seed(1)
def rejected(fn,*a):
    try:
        with contextlib.redirect_stdout(io.StringIO()): fn(*a)
    except (S.Bad,A.Bad,KeyError,ValueError,TypeError): return True
    return False
tot=0
for M in (5,6,7,8):
    C=json.load(open(f"certificates/M{M}.json")); assert not rejected(S.check,C)
    def bad(edit,name):
        global tot
        D=copy.deepcopy(C); edit(D); assert rejected(S.check,D),(M,name); tot+=1
    bad(lambda D:D["chain"].pop(len(D["chain"])//2),"chain member removed")
    bad(lambda D:D["chain"].append([M-1,1]),"duplicate in chain")
    if M>=6: bad(lambda D:D["chain"].append([3,3]+[1]*(M-6)) if M!=7 else D["chain"].append([5,1,1]),"extra incomparable member")
    if M>=6: bad(lambda D:D["chain"].__setitem__(1,[M-2,1,1]),"wrong chain member")
    for _ in range(25): bad(lambda D:D["cert"].pop(random.randrange(len(D["cert"]))),"line removed")
    for _ in range(10):
        def worst(D):       # compare with the concentrated placement (M) where the spread one is needed
            l=random.choice([l for l in D["cert"] if l[0] in "AC" and l[2]==0]); l[4]=[M]
        bad(worst,"wrong dominating placement")
    bad(lambda D:D["cert"][0].__setitem__(2,99),"cell out of range")
    bad(lambda D:D["cert"][0].__setitem__(1,D["cert"][0][1]+"01"),"box shrunk")
    bad(lambda D:D["cert"][0].__setitem__(3,D["chain"][0]),"wrong placement")
F=json.load(open("certificates/failures.json"))
def badF(edit):
    global tot
    D=copy.deepcopy(F); edit(D["points"]); assert rejected(A.part1,D["points"]); tot+=1
badF(lambda p:p.pop()); badF(lambda p:p[0]["points"][0].__setitem__("PF","1/10")); badF(lambda p:p[0]["points"][0].__setitem__("best",[3,2,2,1,1]))
badF(lambda p:p[0]["points"].__setitem__(1,p[0]["points"][0])); badF(lambda p:p[1]["points"][1].__setitem__("PF","1/2"))
badF(lambda p:p[0]["points"][0].__setitem__("PD","1/5"))
assert rejected(A.part3,13,20,lambda M:2); tot+=1       # wrong PF at PD=1: parts 3 appear
assert rejected(A.part3,13,20,lambda M:40); tot+=1      # PF too small: too many ones
print("mutations rejected:",tot)
assert A.incomparable((3,2,1,1,1,1),(2,2,2,2,1))
# optimum forced by Lemmas A and B, against exhaustive exact optimisation
for M in range(13,19):
    f=Q(1,M); val={p:A.Phi(p,f) for p in A.partitions(M,M)}; top=max(val.values())
    for p in val:
        if val[p]==top:
            print("M",M,"PF=1/M, PD->PF: optimum",p,"; ones forced:",A.ones_forced(M)); assert p[0]>=3 and p.count(1)>=A.ones_forced(M)
# part 3 against exhaustive search
def at_one(p,f):
    s=q=Q(1)
    for k in p: q*=1-f**k; s+=q
    return s
for M in (13,16,18,22):
    f=Q(1,A.cof(M)); val={p:at_one(p,f) for p in A.partitions(M,M)}; top=max(val.values()); arg=[p for p in val if val[p]==top]
    print("M",M,"PD=1, PF",f,"optimum",arg); assert all(p[0]<=2 and len(p)<=A.ones_forced(M) for p in arg)
# cell polynomials against the definition, at random points
from math import log
n=0
for M in (6,7,8):
    thr=sorted({Q(a,b) for a in range(1,M) for b in range(1,M) if a+b<=M})
    for v in A.partitions(M,M):
        if len(v)==M: continue
        for _ in range(6):
            f,d=sorted(Q(random.randrange(1,60),60) for _ in range(2))
            if f==d: continue
            t=log((1-f)/(1-d))/log(d/f)
            if min(abs(t-float(q)) for q in thr)<1e-9: continue
            i=sum(float(q)<t for q in thr); r=thr[0]/2 if i==0 else thr[-1]*2 if i==len(thr) else (thr[i-1]+thr[i])/2
            assert sum(c*f**a*(1-f)**b*d**k*(1-d)**l for (a,b,k,l),c in S.cell_terms(v,r).items())==A.correct(v,f,d,True); n+=1
print("cell polynomial evaluations agreeing with the definition:",n)
print("ALL PASSED")

# --- the two later certificates, run through their command-line checkers ---
import sys, json, subprocess, tempfile, os
def run(chk,text):
    with tempfile.NamedTemporaryFile("w",suffix=".json",dir=os.environ.get("MUT_TMP"),delete=False) as t: t.write(text)
    r=subprocess.run([sys.executable,chk,t.name],capture_output=True,text=True); os.unlink(t.name); return r.returncode==0
F=json.load(open("certificates/forced.json")); L=json.load(open("certificates/fixed_lines.json")); n2=0
assert run("check_forced.py",json.dumps(F)) and run("check_fixed_lines.py",json.dumps(L))
for M in (6,7,8):                                   # drop a line, or swap the winners of two lines: must be rejected
    I=[i for i,r in enumerate(F) if r["M"]==M]
    G=[r for i,r in enumerate(F) if i!=I[2]]; assert not run("check_forced.py",json.dumps(G)); n2+=1
    G=json.loads(json.dumps(F)); G[I[1]]["best"],G[I[3]]["best"]=G[I[3]]["best"],G[I[1]]["best"]; assert not run("check_forced.py",json.dumps(G)); n2+=1
for c,q,key,val in ((0,0,"PD","1"),(0,0,"PF","17/36"),(0,1,"best",[3,3,3,3,1]),(1,1,"best",[5,5,3,3]),(1,0,"best",[6,4,3,3]),(1,0,"PD","39/40"),(1,1,"PF","2/3")):
    G=json.loads(json.dumps(L)); G[c]["points"][q][key]=val; assert not run("check_fixed_lines.py",json.dumps(G)),(c,q,key); n2+=1
print(f"later certificates: {n2} corruptions rejected"); print("ALL PASSED (later certificates)")
