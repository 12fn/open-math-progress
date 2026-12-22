"""Generate comparison.json by multiplying formal polynomials in D-4 and exponential bases."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json
here=Path(__file__).resolve().parent
data=json.loads((here/'certificate.json').read_text())
def add(*args):
 r=defaultdict(int)
 for a in args:
  for k,v in a.items():r[k]+=v
 return {k:v for k,v in r.items() if v}
def mul(*args):
 r={(0,1):1}
 for a in args:
  z=defaultdict(int)
  for (i,x),v in a.items():
   for (j,y),w in r.items():z[i+j,x*y]+=v*w
  r=z
 return add(r)
def c(i):return {(0,1):i}
D={(1,1):1,(0,1):4}
def table(t,m):
 return add(*(mul({(0,b):v*b//m},*(add(D,c(-i))for i in range(k))) for k,b,v in data[t]))
H=table('hU',4);G=table('gU',16)
P=mul(H,H,add(mul(D,c(2)),c(-4),{(0,F(3,2)):3}))
Q=mul(D,G)
def shift(p):return {(i,x):v*x for (i,x),v in p.items()}
def der(p):return {(i-1,x):i*v for (i,x),v in p.items() if i}
def sub(p,q):return add(p,mul(c(-1),q))
def summarize(r,t):
 out=[]
 for i in sorted(set(i for i,b in r)):
  a=sorted([(b,v) for (j,b),v in r.items() if j==i],reverse=True)
  s=[v*b**t for b,v in a]
  out.append([len(a),str(min(sum(s[:k+1]) for k in range(len(s)))),str(sum(s)),str(sum(v*b for b,v in a))])
 return out
result={'length':summarize(sub(mul(shift(P),Q),mul(P,shift(Q))),0),
        'population':summarize(sub(mul(P,der(Q)),mul(der(P),Q)),2)}
with open(here/'comparison.json','w') as f:
 for line in ['{','  "length": '+json.dumps(result['length'])+',','  "population": '+json.dumps(result['population']),'}']:print(line,file=f)
