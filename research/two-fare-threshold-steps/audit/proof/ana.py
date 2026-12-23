import sys,glob
from mpmath import mp,mpf,log
mp.dps=40
def rich(xs,ns,alpha0,step,K):
    # fit x = c0 + sum c_k n^-(alpha0+(k-1)step)
    from mpmath import matrix,lu_solve
    A=matrix(K+1,K+1);b=matrix(K+1,1)
    for i in range(K+1):
        A[i,0]=1
        for k in range(1,K+1): A[i,k]=mpf(ns[i])**(-(alpha0+(k-1)*step))
        b[i]=xs[i]
    return lu_solve(A,b)[0]
for f in sorted(glob.glob('out_*.txt')):
    l1,l2,p1,p2=[mpf(z) for z in f[4:-4].split('_')]; L=l1+l2;a=l2/log(L/l1);d=1/a
    T={0:mpf(0)};Q={}
    for s in open(f):
        s=s.split()
        if s[0]=='T':T[int(s[1])]=mpf(s[2])
        if s[0]=='Q':Q[int(s[1])]=(mpf(s[2]),mpf(s[3]))
    N=max(T); 
    if N<50: continue
    print(f,'N',N,'delta',mp.nstr(d,12),'max|T-dn|/d',mp.nstr(max(abs(T[n]-d*n) for n in T)/d,5))
    for n in (1,2,10,25,100,200,400,N):
        if n in T and n<=N: print('  n',n,'T',mp.nstr(T[n],15),'w-d',mp.nstr(T[n]-T[n-1]-d,6),'T-dn',mp.nstr(T[n]-d*n,10),'n2',mp.nstr(n*n*(T[n]-T[n-1]-d),6))
    ks=sorted(k for k in Q if k%50==0 and k<=N)
    X=lambda n:log(l2*L*Q[n][0]/(2*a*(L-a)*Q[n][1]))/l2
    if len(ks)>=4:
        g=[N*j//6//50*50 for j in range(1,7)]; g=sorted(set(z for z in g if z>=50))[-5:]
        for K in range(1,len(g)):
            gg=g[-(K+1):]
            print('   K',K,'xinf direct (powers 1/n)',mp.nstr(rich([T[n]-d*n for n in gg],gg,1,1,K),9),'| (n^-1,n^-3/2..)',mp.nstr(rich([T[n]-d*n for n in gg],gg,1,mpf(1)/2,K),9),'| from moments (n^-1/2 powers)',mp.nstr(rich([X(n) for n in gg],gg,mpf(1)/2,mpf(1)/2,K),9))
