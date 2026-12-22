"""Standalone integer certificate verifier. No solver or third-party libraries."""
import json
import sys
from fractions import Fraction
from pathlib import Path

def require(condition, message):
    if not condition:
        raise ValueError(message)

def verify(rows):
    pairs = {(s,S) for S in range(1,7) for s in range(S)} | {(0,11)}
    require(type(rows) is list and len(rows)==len(pairs), "coverage")
    table = {}
    for r in rows:
        keys = 's S t T g d off on weights'.split()
        require(type(r) is dict and set(r)==set(keys), "fields")
        s,S,t,T,g,d,f,n,w = (r[k] for k in keys)
        require(all(type(v) is int for v in [s,S,t,T,g,d]), "scalars")
        require((s,S) in pairs, "unexpected or duplicate pair")
        pairs.remove((s,S))
        require((t,T)==(7,14 if s>=3 and S==s+1 else 13), "candidate")
        require(s<=t<T and 0<=s<S<=T<=23 and d>0, "policy or scale")
        require(all(type(v) is list for v in (f,n,w)) and len(f)==len(n)==24
                and len(w)==(0 if s else 27), "dimensions")
        require(all(type(v) is int and v>=0 for v in f+n+w) and not any(n[:s+1]), "entries")

        # Integer residuals for 10 times the average-cost equations.
        for i in range(24):
            recovery = n[i] if i>s else n[S]+d*(4+S-i)
            stock = 10*i*d
            demand = 10*f[i-1] if i else 10*f[0]+500*d
            require(stock+demand+recovery==11*f[i]+10*g, "off equation")
            if i<=s:
                continue
            after = n[i-1] if i>s+1 else n[S]+d*(4+S-s)
            need = 10*g+11*n[i]-stock-10*after
            for y in range(i,24):
                disruption = f[y]+(d*(29+8*(y-i)) if y>i else 0)
                require(disruption>=need, "cheaper action")
                if y==(T if i<=t else i):
                    require(disruption==need, "on equation")
        require(240*d-abs(n[23]-f[23])>=10*g, "tail")
        table[s,S] = Fraction(g,d)

        if s==0:
            # Direct forward flow, allowing self events. State indices 0..13 off,
            # 14..26 on. Compute (18)-(21) separately from the bias.
            require(sum(w)>0, "empty measure")
            inflow = [0]*27
            holding = regular = emergency = 0
            for j,a in enumerate(w):
                i = j if j<=13 else j-13
                holding += 10*i*a
                if j<=13:
                    inflow[max(i-1,0)] += 10*a
                    inflow[13+(i or S)] += a
                    if not i: regular += (4+S)*a
                else:
                    inflow[13+(S if i==1 else i-1)] += 10*a
                    if i==1: regular += 10*(4+S)*a
                    inflow[T if i<=t else i] += a
                    if i<=t: emergency += (29+8*(T-i))*a
            require(inflow==[11*a for a in w], "balance")
            total = holding + 500*w[0] + regular + emergency
            require(total*d==10*g*sum(w), "stationary cost")
    require(not pairs, "missing pair")
    for S in range(1,7):
        require(all(table[0,S]<table[s,S] for s in range(1,S)), "minimum")
        require(all(table[s,S]<table[s+1,S] for s in range(S-1)), "regular threshold order")
    a,b,c,d,e,f,u = values = [table[0,S] for S in (1,2,3,4,5,6,11)]
    require(a>b>c>d>e and f>e>u, "stopping comparison")
    for v,k in zip(values,[18755783,18130863,17958547,17900521,17889113,17901756,17804574]):
        require(abs(10**6*v-k)<Fraction(1,2), "rounding")
    return values

if __name__=='__main__':
    data = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
    for S,v in zip([1,2,3,4,5,6,11],verify(json.loads(data.read_text()))):
        print(f"{'F' if S<7 else 'C'}({S}) = {v}  ~ {float(v):.6f}")
