#!/usr/bin/env python3
"""Which orders have a single circle? Computes proof.md, Sections 5.2 and 5.3. Python 3 standard library only.

usage: ranges.py [LIMIT] [--without N]     default limit 60000
Prints every order from 17 to LIMIT that is not reached, compares the list with open-orders.txt (exit code 1 if it differs),
then checks the steps for all larger orders. --without N leaves the explicit order N out.
Inputs: rows.txt, logs/ (first number of each line: an explicit order), plans/ (file names; check_plans.py checks the files), joins.txt."""
import os,sys,glob
HERE=os.path.dirname(os.path.abspath(__file__)); at=lambda *p: os.path.join(HERE,*p)
def need(ok,why):
    if not ok: sys.exit("FAILED: %s"%(why,))
argv=sys.argv[1:]; without=None
if "--without" in argv: i=argv.index("--without"); without=int(argv[i+1]); del argv[i:i+2]
need(len(argv)<=1,"unknown argument"); LIM=int(argv[0]) if argv else 60000; need(LIM>=5000,"limit below 5000")

def intervals(b,lo,hi):                     # maximal runs of ones of the bit mask b in lo..hi
    s=bin(b)[2:][::-1].ljust(hi+1,'0'); out=[]; i=lo
    while True:
        i=s.find('1',i,hi+1)
        if i<0: return out
        j=s.find('0',i,hi+1); j=hi+1 if j<0 else j
        out.append((i,j-1)); i=j

Q={int(l.split()[0])**int(l.split()[1]) for l in open(at("joins.txt"))}; need(len(Q)==67,"67 joins")
rows={int(l.split()[0]) for l in open(at("rows.txt"))}

# explicit orders. The parameters in each line must give the order in its first place.
exp=set()
for name in sorted(glob.glob(at("logs","*.txt"))):
    for l in open(name):
        z=l.split(); n,t,cp=map(int,z[:3])
        if name.endswith("E.txt"):          # n t cp k deleted-points seed
            k=int(z[3]); cut=k; need(n==k*t+cp-len(set(z[4].split(','))),l)
        else:                               # n t cp a e m sizes seed
            a,e,m=map(int,z[3:6]); sizes=[int(x) for x in z[6].split(',') if x!='-']
            need(n==a*t+sum(sizes)-cp*e+m+cp and len(sizes)==e and 17<=a and a+e+m<=39,l)
            cut=a*(1 if t%2 or cp or t==32 else 2)+e
        need(t*t>10*((cut+1)//2+1),l)       # some block keeps its window, proof.md 5.1 (count.cpp also looks for a window)
        exp.add(n)
print("explicit orders: %d, from %d to %d"%(len(exp),min(exp),max(exp)))
if without is not None: need(without in exp,"not an explicit order"); exp.remove(without); print("left out on purpose:",without)
have=0
for n in rows|exp|{243}: have|=1<<n

plans={}
for name in glob.glob(at("plans","*.txt")):
    f,a,e=map(int,os.path.basename(name)[:-4].split('.')); plans.setdefault(f,set()).add((a,e))
print("plans:",sum(map(len,plans.values())))

# group sizes t = f*d. The smaller of f+1 and d+1 bounds the number of groups.
T=[(243,243,243)]+[(f*d,f,d) for f,d in ((19,19),(23,17),(23,19),(25,19),(23,23),(25,25),(27,27),(31,31))]+[(37*d,37,d) for d in Q if d>=37]
for t,f,d in sorted(T):
    need(f in Q and d in Q,"join"); pl=[(a,e) for a,e in plans.get(f,()) if a+e<=min(f,d)+1]
    if 17*t+17>LIM: continue
    need(have>>t&1,"no circle of order %d"%t); need(pl and max(a+e for a,e in pl)<=39,"plans for %d"%t)
    # the cut-down sizes are orders in 17..t that have a circle. These are final, since every new order exceeds 17t.
    runs=intervals(have,17,t); S=[1]; got=0
    for i in range(max(e for a,e in pl)):
        r=0
        for lo,hi in runs:                  # all shifts of S[-1] by lo..hi
            y=S[-1]<<lo; s=1; w=hi-lo
            while s<=w: sh=min(s,w+1-s); y|=y<<sh; s+=sh
            r|=y
        S.append(r)
    for a,e in pl: got|=S[e]<<(a*t)
    have|=got&((1<<(LIM+1))-1)
gaps=intervals(~have&((1<<(LIM+1))-1),17,LIM); total=sum(j-i+1 for i,j in gaps)
print("orders from 17 to %d without a circle here: %d"%(LIM,total)); print(' '.join(str(i) if i==j else "%d-%d"%(i,j) for i,j in gaps))
listed=[tuple(map(int,(x.split('-')*2)[:2])) for x in open(at("open-orders.txt")).read().split()]
need(gaps==listed,"this differs from open-orders.txt")
print("this is the list in open-orders.txt")

# all larger orders. Lemma 3: t = 37*D, orders 424..t known, t >= 1272 -> [17t+424, c't].
need((17,1) in plans[37] and all((a,3) in plans[37] for a in range(17,34,2)),"plans of Lemma 3")
top=lambda c: min(c,36)//2*2
period=sorted([(d,top(d+1)) for d in Q if d>=37]+[(25*25,top(26)),(27*27,top(28)),(31*31,top(32)),(37*37,top(38))])
worst=(0,)
for (d,c),(d2,c2) in zip(period,period[1:]):
    need(17*d2<c*d and 37*c*d+1>=17*37*d2+424,(d,d2)); worst=max(worst,(17*d2/(c*d),d,d2))
need(period[0][0]==37 and period[-1][0]==37*37,"period"); start=17*37*37+424; need(start<=LIM,"limit too small")
print("Lemma 3: all %d steps from D=37 to D=37*37 close, largest ratio %.3f (from %d to %d). Every order from %d on is reached."%((len(period)-1,)+worst+(start,)))
