import sys
from decimal import *
getcontext().prec=205
D=Decimal
for l in open('runs.txt'):
    z=l.split();nm=z[0];N=int(z[1]);R=int(z[3]);k=int(z[4]);lam=[D(v)/R for v in z[5:5+k]];P=int(z[5+k]);p=[D(v)/P for v in z[6+k:]]
    T={j:{0:D(0)} for j in range(2,k+1)}
    try:
        for q in open(f'run_{nm}.txt'):
            q=q.split()
            if len(q)==4 and len(q[3])>50: T[int(q[1])][int(q[2])]=D(q[3])
    except FileNotFoundError: continue
    print('==',nm,'lam',[str(v) for v in lam],'p',[str(v) for v in p])
    for j in range(2,k+1):
        L1=sum(lam[:j-1]);L2=sum(lam[:j]);d=(L2/L1).ln()/lam[j-1]; x=L1*d; rho=x*(1-x).exp()
        ok=all(T[j][n]>T[j][n-1] for n in T[j] if n>0) and (j==2 or all(T[j][n]<T[j-1][n] for n in T[j] if n>0 and n in T[j-1]))
        s=' '.join('%d: %+.2e'%(n,T[j][n]-T[j][n-1]-d) for n in (25,50,100,200,400,700,1000,1500,2000) if n in T[j] and n-1 in T[j])
        m=max(n for n in T[j]); mx=max(abs(T[j][n]-d*n) for n in T[j])
        print('  fare %d delta %.8f rho %.5f order_ok %s max|T-dn| %.3f  T-dn at n=%d %.5f  width-delta  %s'%(j,d,rho,ok,mx,m,T[j][m]-d*m,s))
