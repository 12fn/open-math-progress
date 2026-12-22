#!/usr/bin/env python3
"""Exact integer check of counterexamples to the SECOND Antal-Scheuring conjecture.
Standard library only.  Payoffs (a,b,c,d) in [0,1], given as integers over a common SCALE.
Conjecture 2: eps_{N-1}>1/N and eps^+_1>1/N  =>  t_fix >= N(N-1).

Words of length N-1, letter i is F_i or G_i.  With Pi=prod F_i:
  Pi*D        = sum_r  G_1..G_r F_{r+1}..F_{N-1}
  Pi*D*T/N    = sum_{a<i<=r} G^a F^{i-1-a} (F_i/(N-i)+G_i/i) G^{r-i} F^{N-1-r}
Everything below is integer arithmetic after multiplying by H=lcm(1..N-1).
"""
import sys
from fractions import Fraction
from math import lcm
def run(N,a,b,c,d):
    F=[0]+[a*(i-1)+b*(N-i) for i in range(1,N)]
    G=[0]+[c*i+d*(N-i-1) for i in range(1,N)]
    assert min(F[1:])>0 and min(G[1:])>0
    H=1
    for k in range(1,N): H=lcm(H,k)
    g=1      # G_1..G_{i-1}
    A=1      # prefixes G^a F^{i-1-a}, 0<=a<i
    Z=0      # marked words currently in the final G-run
    E=0      # marked words, total over r
    for i in range(1,N):
        Z=Z*G[i]+A*(H//(N-i)*F[i]+H//i*G[i])
        E=E*F[i]+Z
        g*=G[i]
        A=A*F[i]+g
    PiF=1
    for i in range(1,N): PiF*=F[i]
    D=A                          # = PiF * sum q_j ; g = PiF*q_{N-1}
    condA = N*PiF > D            # eps^+_1 = 1/sum q > 1/N
    condB = N*g   > D            # eps_{N-1} = q_{N-1}/sum q > 1/N
    ratio = Fraction(E,(N-1)*H*D)   # T/(N(N-1))
    return condA,condB,ratio,Fraction(N*PiF,D),Fraction(N*g,D),(F[1]>G[1],F[N-1]<G[N-1])
def dec(x): return int(x*10**9)/10**9
if __name__=='__main__':
    # self-test: neutral gives exactly 1, N=2 gives 1
    assert run(7,1,1,1,1)[2]==1 and run(2,3,5,7,11)[2]==1
    tests=[(3000,0,10**7,5011,9985680,10**7),(3000,1,10**8,50110,99856800,10**8),(2500,0,10**8,59460,99838260,10**8),(10000,0,10**5,16,99942,10**5),(10000,1,10**6,160,999420,10**6)]
    for N,a,b,c,d,s in tests:
        A,B,r,ra,rb,inv=run(N,a,b,c,d)
        print(f"N={N} (a,b,c,d)=({a},{b},{c},{d})/{s}: N*eps1+={dec(ra)} N*eps_(N-1)={dec(rb)} "
              f"T/(N(N-1))={dec(r)} mutual invasion={inv} COUNTEREXAMPLE={A and B and r<1}",flush=True)
        assert A and B and r<1 and all(inv)
