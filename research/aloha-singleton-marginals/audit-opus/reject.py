"""Hostile certificate tests against the author's checker (imported, bytecode off).
Goes beyond +1/10000: signs, swaps, coherent changes, removal, wrong model conventions. Also validates slot-24 by own forward propagation."""
import sys, json, copy
from fractions import Fraction as F
from pathlib import Path
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent.parent/'checks'; sys.path.insert(0,str(R))
import check
o=json.loads((R/'certificate.json').read_text()); print("original:",check.verify(o))
def fwd(shared,early=False,n=24):
    d={(0,0):1}; k=0
    for _ in range(n):
        e={}
        for (i,j),w in d.items():
            for s,t,ws in ([(0,0,2),(1,1,2)] if shared else [(0,0,1),(0,1,1),(1,0,1),(1,1,1)]):
                for a,b,wa in ((0,0,9),(0,1,3),(1,0,3),(1,1,1)):
                    x=(max(i+a-s,0),max(j+b-t,0)) if early else (max(i-s,0)+a,max(j-t,0)+b)
                    e[x]=e.get(x,0)+w*ws*wa
        d=e
    return F(4,5)*F(d[0,0],64**n)
for nm in ('independent','shared'):
    v=fwd(nm=='shared'); print(nm,"slot 24 own forward",float(v), F(o['slot24'][nm])==v); assert F(o['slot24'][nm])==v
bad=[]
def T(name,f):
    c=copy.deepcopy(o); f(c)
    try: check.verify(c); print("ACCEPTED",name); bad.append(name)
    except (ValueError,KeyError,ZeroDivisionError,TypeError) as e: print("rejected",name,"|",type(e).__name__,e)
T("swap slot24",lambda c:c['slot24'].update(independent=o['slot24']['shared'],shared=o['slot24']['independent']))
T("early-arrival slot24",lambda c:c['slot24'].update(shared=str(fwd(True,True))))
T("swap laws",lambda c:c['laws'].update(independent=o['laws']['shared'],shared=o['laws']['independent']))
T("independent := shared",lambda c:c['laws'].update(independent=o['laws']['shared']))
T("anticorrelated pair",lambda c:c['laws'].update(shared={"0":"0","1":"1/10","2":"1/10","3":"0","4":"0","5":"2/5","6":"2/5","7":"0"}))
T("rate 17/80",lambda c:c['arrival'].__setitem__(2,"17/80"))
T("rate 1/5",lambda c:c['arrival'].__setitem__(2,"1/5"))
T("negative mass",lambda c:c['laws']['shared'].update({"1":"-1/10","3":"1/5"}))
T("other geometric law",lambda c:c['stationary'].update(empty="1/4",one="3/8",ratio="1/2"))
T("negative gap",lambda c:c['stationary'].update(gap="-1/160"))
T("extra key",lambda c:c.update(x=1))
T("access 1/2",lambda c:c.update(attempt=["1/2"]*3))
T("missing atom",lambda c:c['laws']['shared'].pop("1"))
print("accepted corruptions:",bad); assert not bad
