# Method 3, second step (needs numpy and scipy; not needed for check.sh). Reads the REST lines of exchanges.cpp. For each game: per PLAYER lower bounds x_i >= u_i for every integer representation, each by an exact certificate:
# multipliers y_S (winning), y_T (losing) >= 0, integers, D>0:  sum y_S 1_S - sum y_T 1_T <= D e_i componentwise, sum y_S >= sum y_T, sum y_T > D (u_i - 1).
# Then D x_i >= sum y_S x(S) - sum y_T x(T) >= sum y_T, so x_i > u_i - 1. Floating point only proposes the multipliers.
# If u itself represents the game, u is the minimum representation. Coalitions are explicit sets of players.
import sys,itertools,re
from fractions import Fraction as Fr
from math import ceil,lcm
import numpy as np
from scipy.optimize import linprog
def coalitions(q,w):
    t=sorted(set(w),reverse=True); m=[w.count(a) for a in t]; Win=[];Los=[]
    for k in itertools.product(*[range(c+1) for c in m]):
        s=sum(a*b for a,b in zip(k,t))
        if s>=q and all(not a or s-b<q for a,b in zip(k,t)): Win.append(k)
        if s<q and all(a==c or s+b>=q for a,b,c in zip(k,t,m)): Los.append(k)
    return t,m,Win,Los
def bound(i,t,m,Win,Los):
    # columns: coalitions up to permuting the players of type i other than one marked player p, and the other types; averaging these permutations is exact
    rows=[]
    for sg,F in ((1,Win),(-1,Los)):
        for k in F:
            for inn in (0,1):
                if inn and not k[i]: continue
                if not inn and k[i]==m[i]: continue
                rows.append([sg*(k[j]-(inn if j==i else 0)) for j in range(len(t))]+[sg*inn,-sg])
    A=np.array(rows,float).T; b=np.array([0 if r[-1]==-1 else 1 for r in rows]); c=np.zeros(len(t)+2); c[len(t)]=1
    r=linprog(-b,A_ub=A,b_ub=c,bounds=(0,None),method='highs'); assert r.status==0
    y=[Fr(float(v)).limit_denominator(2000) for v in r.x]; idx=[j for j,v in enumerate(y) if v]
    for a in range(len(t)+2):   # exact check of the certificate
        assert sum(y[j]*rows[j][a] for j in idx)<=(1 if a==len(t) else 0)
    assert all(y[j]>0 for j in idx)
    v=sum(y[j] for j in idx if rows[j][-1]==1)
    return ceil(v),v
def main():
    n=0;bad=[]
    for l in open(sys.argv[1]):
        if not l.startswith('REST'): continue
        q=int(re.search(r'q=(\d+)',l)[1]); w=list(map(int,re.search(r'\[(.*?)\]',l)[1].split()))
        t,m,W,L=coalitions(q,w); u=[bound(i,t,m,W,L)[0] for i in range(len(t))]
        f=lambda k:sum(a*b for a,b in zip(k,u))
        n+=1
        if not min(map(f,W))>max(map(f,L)): bad.append((q,w,u)); print('NOT SETTLED',q,w,'bounds',u,flush=True)
    print(sys.argv[1],'games',n,'settled by certificates',n-len(bad),'not settled',len(bad))
if __name__=='__main__': main()
