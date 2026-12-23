#!/usr/bin/env python3
"""Rank test of Theorem A, separate from the proof author's programs.  Standard library only.

Coefficients of the input-output equation come from the Faddeev-LeVerrier recursion modulo 2^61-1.  Derivatives come from exact
interpolation (each coefficient is a polynomial of degree at most n in each rate).  Ranks are taken at random points, so this is
evidence and not proof.  Random graphs in which every compartment can reach the single output, 1 or 2 inputs.

  --leaks contain      leaks at every input and output, plus some others   (Theorem A: the dimension never changes)
  --leaks miss-output  leaks everywhere except at the output               (altered statement: it must fail)
  --leaks avoid        leaks at no input and no output                     (altered statement: it must fail)

Prints one summary line.  Exit code 0: no violation.  Exit code 1: at least one model where the dimension changes."""
import argparse, random, sys
P=(1<<61)-1
def coefficient_map(A,In,o):
    n=len(A); M=[[int(i==j) for j in range(n)] for i in range(n)]; c=[]; minors=[M[o][i] for i in In]
    for k in range(1,n+1):
        AM=[[sum(A[i][l]*M[l][j] for l in range(n))%P for j in range(n)] for i in range(n)]
        ck=-sum(AM[i][i] for i in range(n))*pow(k,-1,P)%P; c.append(ck)
        M=[[(AM[i][j]+(ck if i==j else 0))%P for j in range(n)] for i in range(n)]
        if k<n: minors+=[M[o][i] for i in In]
    return c+minors
def derivative_weights(deg):          # weights w with f'(0) = sum w[a] f(a) for polynomials of degree <= deg
    w=[]
    for a in range(deg+1):
        num=0; den=1
        for b in range(deg+1):
            if b==a: continue
            den=den*(a-b)%P; pr=1
            for c in range(deg+1):
                if c not in (a,b): pr=-pr*c%P
            num+=pr
        w.append(num*pow(den,-1,P)%P)
    return w
def jacobian(f,x,deg):
    w=derivative_weights(deg); f0=f(x); rows=[]
    for i in range(len(x)):
        tot=[w[0]*u%P for u in f0]
        for a in range(1,deg+1):
            y=x[:]; y[i]+=a; tot=[(t+w[a]*u)%P for t,u in zip(tot,f(y))]
        rows.append(tot)
    return rows
def rank(M):
    M=[r[:] for r in M]; r=0
    for c in range(len(M[0]) if M else 0):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; iv=pow(M[r][c],-1,P); M[r]=[v*iv%P for v in M[r]]
        for i in range(r+1,len(M)):
            q=M[i][c]
            if q: M[i]=[(a-q*b)%P for a,b in zip(M[i],M[r])]
        r+=1
        if r==len(M): break
    return r
def dimension(rnd,n,E,In,o,L):
    def f(x):
        A=[[0]*n for _ in range(n)]
        for (j,i),v in zip(E,x): A[i][j]=v%P; A[j][j]=(A[j][j]-v)%P
        for l,v in zip(L,x[len(E):]): A[l][l]=(A[l][l]-v)%P
        return coefficient_map(A,In,o)
    return rank(jacobian(f,[rnd.randrange(1,P) for _ in range(len(E)+len(L))],n))
def main():
    ap=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--models',type=int,default=600); ap.add_argument('--seed',type=int,default=5)
    ap.add_argument('--sizes',type=int,nargs='+',default=[3,4,5,6]); ap.add_argument('--leaks',choices=['contain','miss-output','avoid'],default='contain')
    a=ap.parse_args(); rnd=random.Random(a.seed); tested=bad=nonmax=0; o=0
    if a.models<1 or min(a.sizes)<2: ap.error('need at least one model and sizes of at least 2')
    while tested<a.models:
        n=rnd.choice(a.sizes); q=rnd.choice([.25,.4,.6]); E=[(j,i) for j in range(n) for i in range(n) if i!=j and rnd.random()<q]
        S={o}
        while True:
            N={j for j,i in E if i in S}-S
            if not N: break
            S|=N
        if len(S)<n: continue
        In=rnd.sample(range(n),rnd.randint(1,2)); T=set(In)|{o}
        if a.leaks=='contain': L=sorted(T|{v for v in range(n) if rnd.random()<.25})
        elif a.leaks=='miss-output': L=[v for v in range(n) if v!=o]
        else: L=[v for v in range(n) if v not in T]
        if len(L)==n: continue
        full=dimension(rnd,n,E,In,o,range(n)); d=dimension(rnd,n,E,In,o,L)
        tested+=1; bad+=d!=full; nonmax+=full<len(E)+len(T)
    print(f"own_rank_check: leaks={a.leaks} models={tested} non-maximal={nonmax} violations={bad}")
    return 1 if bad else 0
if __name__=='__main__': sys.exit(main())
