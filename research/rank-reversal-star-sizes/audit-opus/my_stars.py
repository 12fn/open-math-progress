"""Independent audit of part 1. Imports nothing from the author's folder.
A) mpmath 60-digit eigenvectors of the 7-class quotient (built from adjacency, no elimination formulas)
B) numpy/scipy eigenvectors of the ACTUAL graphs: see my_graphs.py."""
import mpmath as mp, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, sys
mp.mp.dps=60
def quotient(k,s,post):
    # x_i t = sum_j m[i][j] x_j
    M=mp.zeros(7)
    def e(i,j,c): M[i,j]=mp.mpf(c)
    e(0,3,1);e(0,4,k);e(3,0,1);e(3,2,1);e(2,3,1);e(2,1,1);e(2,6,k);e(1,2,1);e(1,5,s)
    e(5,1,1);e(4,0,1);e(4,4,k-1);e(6,2,1);e(6,6,k-1)
    if post: e(0,1,1);e(1,0,1)
    return M
def perron(k,s,post):
    M=quotient(k,s,post)
    N=np.array(M.tolist(),dtype=float); w,v=np.linalg.eig(N); i=np.argmax(w.real)
    lam=mp.mpf(w[i].real); x=mp.matrix([mp.mpf(abs(z)) for z in v[:,i].real])
    for _ in range(5):   # Rayleigh-type inverse iteration with left/right
        A=M-(lam+mp.mpf(10)**-45)*mp.eye(7)
        try: y=mp.lu_solve(A,x)
        except ZeroDivisionError: break
        j=max(range(7),key=lambda q:abs(y[q])); lam=lam+mp.mpf(10)**-45+x[j]/y[j]
        x=y/y[j]
    r=M*x-lam*x
    assert max(abs(z) for z in r)<mp.mpf(10)**-40 and all(z>0 for z in x) ,(k,s,post,r)
    return lam,[x[i]/x[0] for i in range(7)]
def classify(k,s):
    _,a=perron(k,s,0); _,b=perron(k,s,1)
    rev = a[4]<a[1] and b[1]<b[4]
    return ('bottom' if a[1]<1 else 'top') if rev else 'none', a, b
def all_violations(k,s):
    """literal Definition 2 (weak version), every z!=0,1, both endpoints; with tie tolerance 1e-30"""
    eps=mp.mpf(10)**-30
    _,a=perron(k,s,0); _,b=perron(k,s,1)
    sg=lambda u:0 if abs(u)<eps else (1 if u>0 else -1)
    out=[]
    for e,o in((0,1),(1,0)):
        for z in range(2,7):
            if z==5 and s==0: continue
            p=sg(a[z]-a[e]);q=sg(b[z]-b[e])
            if (p<0 and q>=0) or (p<=0 and q>0): out.append((e,z,'top' if sg(a[e]-a[o])>0 else 'bottom'))
    return out
def table2():
    """[Added for publication: rebuilds the 48 pairs of Table 2 instead of copying them, and
    confirms them by the SHA-256 of the sorted list of lines "k s".]"""
    import hashlib
    B=lambda k: mp.mpf(k)**2-mp.mpf(k)**mp.mpf('1.5')-mp.sqrt(k)/2
    tab=[(k,s) for k in range(8,77) for s in range(int(B(k))-1,int(B(k))+3) if classify(k,s)[0]=='bottom']
    tab=sorted(tab+[(31,786),(61,3241),(69,4184)])
    h=hashlib.sha256(''.join(f'{k} {s}\n' for k,s in tab).encode()).hexdigest()
    assert h=='8409f1daf08d5069adefc5b403caf804863b3b6ae962ec613748edf363ece886'
    return tab
if __name__=='__main__':
    B=lambda k: mp.mpf(k)**2-mp.mpf(k)**mp.mpf('1.5')-mp.sqrt(k)/2
    bad=[k for k in list(range(4,400))+[1000,5000,10**5] if classify(k,B(k))[0]!='bottom']
    print('B(k) fails at',bad, '; k=1..3 status of B:',[classify(k,B(k))[0] if B(k)>0 else None for k in(1,2,3)])
    # exhaustive literal integer search, small k: all s
    win={}
    for k in range(1,23):
        L=[]
        for s in range(0,k*k+3*k+12):
            v=all_violations(k,s)
            if any(t=='bottom' for _,_,t in v): L.append((s,v))
        win[k]=L
    print('exhaustive bottom violations k<=22:'); [print(k,win[k]) for k in win]
    # nearby search k up to 300
    sol=[]
    for k in range(4,301):
        b=int(mp.floor(B(k)))
        for s in range(b-3,b+5):
            if classify(k,s)[0]=='bottom': sol.append((k,s))
    print('count 8..300',sum(k>=8 for k,_ in sol), 'max per k',max(sum(1 for q in sol if q[0]==k) for k in range(4,301)))
    tab=table2()
    print('table non-bottom:',[(q,classify(*q)[0],mp.nstr(classify(*q)[1][1],12)) for q in tab if classify(*q)[0]!='bottom'])
    print('solutions 4<=k<=76 absent from Table 2:',[q for q in sol if q[0]<=76 and q not in tab])
    print('notebook extras:',[(q,classify(*q)[0],mp.nstr(classify(*q)[1][1],12)) for q in[(77,5249),(78,5391),(80,5680),(82,5977),(84,6282)]])
    sq=[(m,[s for k,s in ((m*m,t) for t in range(m**4-m**3-m-3,m**4-m**3+m)) if classify(k,s)[0]=='bottom']) for m in range(2,16)]
    print('squares',sq,[ (m,m**4-m**3-m/2) for m in range(2,16) if m%2==0])
