# Vehicle sharing with two stations and a price per charger: stopping at the first step without profit misses the optimum.
# Fleet M. A vehicle waits at station i for a customer (customers arrive at rate al), drives to the other station
# (mean time T, no queue), is charged there (mean time t, V_j chargers), waits there, and so on.
# Throughput = trips per unit of time that start at station 1. Exact fractions (normalising constants).
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from fractions import Fraction as F
from math import factorial
def conv(a,b): return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(len(a))]
def TH(M,T,al,t,V):
    g=conv([F(1,al)**n for n in range(M+1)],[F(1,al)**n for n in range(M+1)])
    h=[T**n/factorial(n) for n in range(M+1)]; g=conv(conv(g,h),h)
    for v in V:
        a=[F(1)]
        for n in range(1,M+1): a.append(a[-1]*t/min(n,v))
        g=conv(g,a)
    return g[M-1]/g[M]
# fleet, trip, arrivals, charging, price, best allocation, profit where the rule stops, best profit
EX=[(5,F(1,3),10,F(1,2),F(1,3),(2,2),F(72770401,84519786),F(429954332,417018351)),
    (10,F(1,3),10,F(1,2),F(1,2),(3,3),F(6944881738917631,8882939479756769),F(66186606923043,48200533729244))]
def run():
    n=0
    steps=0
    for M,T,al,t,c,best,stop,top in EX:
        h={(a,b):TH(M,T,al,t,(a,b))-c*(a+b) for a in range(1,M+1) for b in range(1,M+1)}
        assert h[2,1]<h[1,1] and h[1,2]<h[1,1]            # the rule stops at once
        assert h[1,1]==stop and h[best]==top, "printed profits"
        assert all(v<h[best] for k,v in h.items() if k!=best) # more than M chargers at a station never help
        w=(1,1)                                          # without the stop the greedy path is best for every total
        while sum(w)<2*M:
            w=max([k for k in ((w[0]+1,w[1]),(w[0],w[1]+1)) if k in h],key=lambda k:h[k])
            steps+=1; assert h[w]==max(v for k,v in h.items() if sum(k)==sum(w))
        print(f"fleet {M}, price {c}: stops at (1,1), profit {h[1,1]} = {float(h[1,1]):.6f}; best {best}, profit {h[best]} = {float(h[best]):.6f}"); n+=1
    assert n==2 and steps==8+18
if __name__=="__main__":
    run(); print("CHECK PASSED")
