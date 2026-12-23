# Written by the second AI referee, in a separate session on another machine, after reading our programs. Published unchanged apart from this header.
# Usage: ref_butterfly.py (prints only; checks/check_main.py asserts the same)
# k x k grid: k row calls, then k column calls. Nobody hears the own item; Lemma 6 and (2) hold with equality (delta>0 for k>=3).
for k in range(2,8):
    n=k*k;q=k-1;C=[[i*k+j for j in range(k)] for i in range(k)]+[[i*k+j for i in range(k)] for j in range(k)]
    K=[1<<i for i in range(n)]
    for c in C:
        u=0
        for p in c:u|=K[p]
        for p in c:K[p]=u
    D=sum(n-bin(x).count('1') for x in K);B=2*k*q;b=2*(n-1)-q-B;d=n-b-k
    print('k',k,'2D',2*D,'Lemma 6',2*n*(n-1)-(n+k)*B,'(2)',b*b+q*b+d*(b-q-2),'(2) planted b-q-1',b*b+q*b+d*(b-q-1),'delta',d)
