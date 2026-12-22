"""Own local multiplicity: nullity of truncated Macaulay (dual space) matrices mod p, at corner 0^n and at shifted boundary points."""
import itertools,random,sys
P=2147483629
def monos(n,d):
    def rec(n,d):
        if n==0: yield ();return
        for a in range(d+1):
            for m in rec(n-1,d-a): yield (a,)+m
    return list(rec(n,d))
def rank(rows):
    piv={};r=0
    for row in rows:
        row=dict(row)
        while row:
            k=min(row)
            if k in piv:
                c=row[k]
                for j,x in piv[k].items():
                    y=(row.get(j,0)-c*x)%P
                    if y: row[j]=y
                    else: row.pop(j,None)
            else:
                iv=pow(row[k],-1,P); piv[k]={j:x*iv%P for j,x in row.items()}; r+=1;break
    return r
def mult(F,n,dmax):
    out=[]
    for d in range(1,dmax+1):
        M=monos(n,d); M.sort(key=sum); idx={m:i for i,m in enumerate(M)}
        rows=[]
        for f in F:
            for m in monos(n,d-1):
                row={}
                for e,c in f.items():
                    k=tuple(x+y for x,y in zip(e,m))
                    if sum(k)<=d: row[idx[k]]=(row.get(idx[k],0)+c)%P
                row={a:b for a,b in row.items() if b}
                if row: rows.append(row)
        out.append(len(M)-rank(rows))
        if len(out)>1 and out[-1]==out[-2]: return out
    return out
def pmul(f,g):
    h={}
    for a,x in f.items():
        for b,y in g.items():
            k=tuple(i+j for i,j in zip(a,b)); h[k]=(h.get(k,0)+x*y)%P
    return h
def padd(*fs):
    h={}
    for f in fs:
        for a,x in f.items(): h[a]=(h.get(a,0)+x)%P
    return {a:x for a,x in h.items() if x}
def system(C,r,t,shift):
    n=len(C)
    e=lambda i:tuple(int(k==i) for k in range(n)); o=(0,)*n
    z=[padd({e(i):1},{o:shift[i]%P}) for i in range(n)]
    s=lambda c,f:{a:c*x%P for a,x in f.items()}
    F=[]
    for i in range(n):
        j=(i+1)%n; A=C[i][0]-C[j][0];B=C[i][1]-C[j][1]
        zz=pmul(z[i],z[j])
        F.append(padd(pmul(padd({o:A%P},z[i],s(-1,z[j])),padd(s(B,zz),s(r[i],z[j]),s(-r[j],z[i]))),s(-t[i],zz)))
    return F
if __name__=='__main__':
    rnd=random.Random(5);R=lambda:rnd.randrange(1,P)
    for n in range(3,7):
        C=[(R(),R()) for _ in range(n)];r=[R() for _ in C];t=[R() for _ in C]
        a=mult(system(C,r,t,[0]*n),n,6); Cs=[(y,x) for x,y in C]; b=mult(system(Cs,r,t,[0]*n),n,6)
        print('generic corner',n,a,'inf corner',b,flush=True)
    for n in (3,4,5,6):
        p=P
        # root of unity of order n mod a prime = 1 mod n
        q=2147483629
        from sympy import isprime
        q=10**9+1
        while not(q%n==1 and isprime(q)): q+=1
        P=q; g=2
        while True:
            w=pow(g,(q-1)//n,q)
            if all(pow(w,k,q)!=1 for k in range(1,n)): break
            g+=1
        C=[(pow(w,i,q),pow(w,-i,q)) for i in range(n)]
        if n<=6: print('regular corner',n,mult(system(C,[37]*n,[86]*n,[0]*n),n,n+2),'pred',n+1,flush=True)
        P=p
    print('shared pins: predicted multiplicity 2^m, or 2 if m=0 and J empty; J points shifted')
    for pat in ['abb','aab','abcd','aabc','aabb','abac','abab','aaab','aabbc','aabcb','ababc','abcbd','aabbcc','ababab','abacad','aabbab']:
        n=len(pat);pt={c:(R(),R()) for c in set(pat)};C=[pt[c] for c in pat];r=[R() for _ in C];t=[R() for _ in C]
        m=sum(pat[i]==pat[(i+1)%n] for i in range(n)); S=[j for j in range(n) if pat[j-1]==pat[(j+1)%n]!=pat[j]]
        res=[]
        for k in range(len(S)+1):
            for J in itertools.combinations(S,k):
                if any((j+1)%n in J for j in J): continue
                sh=[0]*n
                for j in J: sh[j]=C[j-1][0]-C[j][0]
                got=mult(system(C,r,t,sh),n,m+3)[-1]; pr=2 if (m==0 and not J) else 2**m
                res.append((J,got,pr)); assert got==pr,(pat,J,got,pr)
        print(pat,'m',m,'S',S,'boundary total(0-type)',sum(x[1] for x in res),'count',2**(n+1)-2*sum(x[1] for x in res),flush=True)
