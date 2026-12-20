"""Three colours for large odd b and even m in the admissible band."""
from ranks import magic

def subset(numbers,k):
    # The first six odds cover [7,41]. Reduce larger requests to this
    # interval before running the short subset search.
    numbers=list(numbers)
    big=set()
    if k>=7 and numbers[:6]==[3,5,7,9,11,13]:
        for x in reversed(numbers[6:]):
            if k>=x+7:
                big.add(x)
                k-=x
        numbers=numbers[:6]
    back={0:None}
    for x in numbers:
        for t in list(back):
            if t+x<=k and t+x not in back:
                back[t+x]=x
        if k in back:break
    S=set()
    while k:
        x=back[k]; S.add(x); k-=x
    return S|big

def odds(N,S):
    # S distinct odds from 1 through 2N-1, with a small number of gaps
    k=S%2
    while k*(2*N-k)<S:k+=2
    assert k*k<=S
    h,t=divmod((S-k*k)//2,k)
    return {i+h+(i>=k-t) for i in range(k)}

def fourteen(z):
    """Sum of fourteen centred permutations equals z. Twice the centred ranks as input."""
    n=len(z)
    for _ in range(2):
        p=[0]*n
        for i,j in enumerate(sorted(range(n),key=z.__getitem__)):
            p[j]=i
            z[j]-=2*i-n+1
        yield p
    assert sum(z)==0 and all(x%2==0 for x in z)
    pos=[i for i in range(n) if z[i]>0]
    neg=[i for i in range(n) if z[i]<=0]
    cycle=[];s=0
    while pos or neg:
        i=(pos if pos and s<=0 else neg).pop()
        s+=z[i]//2
        cycle.append((i,s))
    mid=(min(t for i,t in cycle)+max(t for i,t in cycle))//2
    for parity in range(2):
        edges=[(cycle[i][0],cycle[(i+1)%n][0],cycle[i][1]-mid)
               for i in range(parity,n,2)]
        for part in range(3):
            free=set(range(n))
            p=[None]*n
            q=p.copy()
            for i,j,d in edges[part::3]:
                if d==0:continue
                x=next(x for x in free if x+d in free)
                free.difference_update([x,x+d])
                p[i]=q[j]=x+d
                p[j]=q[i]=x
            for i in range(n):
                if p[i] is None:p[i]=q[i]=free.pop()
            yield p
            yield [n-1-x for x in q]

def tuning(a,b,W):
    N=a*b
    # local labels 0..2N-1, start u at low end
    if b<31:
        from low import five
        u,*ranks=five(N//2,N-W)
    else:
        F=odds(N,N*W//2)
        u=[2*N-1-i if N-1-i in F else i for i in range(N)]
        ranks=fourteen([N-1+W-2*x for x in u])
    v=[2*N-1-x for x in u]
    cols=[(u,v)]+[(p,[N-1-x for x in p]) for p in ranks]
    free=set(range(N)); order=[[] for i in range(a)]
    for u,v in cols:
        idx={u[i]:i for i in free}
        c=0
        for x,i in sorted(idx.items()):
            if i in free and x+1 in idx and idx[x+1] in free:
                j=idx[x+1]; free.difference_update([i,j])
                order[c].append(i); order[c+1].append(j)
                u[i],u[j]=u[j],u[i]
                c+=2
                if c==a:break
        assert c==a
    for L in order:
        while len(L)<b:L.append(free.pop())
    I=sum(order,[])
    return [([p[i] for i in I],[q[i] for i in I]) for p,q in cols]

def group(a,b,X,marked):
    # target doubled group deviation X. Marked positive positions have lower rank.
    r=a//2; d=len(marked);h=b-d
    assert d in [0,2,4]
    L=[[] for _ in range(a)]
    if r==1:
        k=(X+d+h*(2*h-1))//2
        off,extra=divmod(k-h*(h-1)//2,h)
        L[0]=[off+i+(i>=h-extra) for i in range(h)]
        L[1]=sorted(set(range(2*h))-set(L[0]))
    else:
        w=r*(h-3)
        sig=1 if (X+d-1)%4==0 else -1
        for i,p in enumerate(magic(a)):
            g=2*(i%r)+((i>=r)==(sig==1))
            L[g]=[w+j*a+x for j,x in enumerate(p)]
        shift=(X+d-sig)//4
        free=set(range(w))
        if shift:
            choices=(x for x in range(w) if x in free and x+shift in free)
            for i in range(a):
                x=next(choices)
                y=x+shift;free.difference_update([x,y])
                L[2*(i//2)].extend([y,a*h-1-x])
                L[2*(i//2)+1].extend([x,a*h-1-y])
        for row in L:
            while len(row)<h:
                x=free.pop();row.extend([x,a*h-1-x])
    out=[]
    for i in range(a):
        A=[]
        for j in range(d//2):
            x=i//2*d+2*j
            A.extend([x+i%2,a*b-2-x+i%2])
        R=[x+r*d for x in L[i]]
        row=[(A if j in marked else R).pop() for j in range(b)]
        assert 2*sum(row)-b*(a*b-1)==X*(-1)**i
        out+=row
    return out

def three(a,b,m):
    assert a>=2 and a%2==0 and b>=9 and b%2 and m%2==0 and 4*b-4<=3*m and m<=4*b-2
    N=a*b; high=m<2*b
    # Use the coordinate system with path labels first. Complement all labels
    # at the end for a high path block.
    if high:
        twice=N*((3*m+4-4*b)*m+1)+m+1-2*b
    else:
        twice=N*(m+1)*(4*b-m-1)+2*b-m-1
    J,W=divmod(twice,2*N)
    flip=subset(range(3,2*m,2),J)
    cols=tuning(a,b,W)
    P=b+m
    perm=group
    if b<31:
        from low import smallgroup,sizes
        perm=smallgroup
        chunks=sizes(b,m)
    path=perm(a,b,-P,[])
    def rev(p):return [N-1-x for x in p]
    u=rev(path)
    total=m-len(cols)
    work=list(range(b))+list(range(len(cols)))
    done=0
    for j in range(1,total+1):
        if j==total:
            cols.append((u,rev(path)))
            break
        marks=[]
        if j%2==0 and work:
            k=4 if b>=31 else chunks[j//2-1]
            marks=work[:k];work=work[k:]
        v=perm(a,b,2*(j+done)-P,marks)
        cols.append((u,v) if j%2 else (v,u))
        u=rev(v)
        for c in range(a):
            for i in marks:u[c*b+i]-=(-1)**c
        done+=len(marks)
    assert not work
    for i in range(N):
        row=[path[i]+1]
        for j,(u,v) in enumerate(cols):
            if j==0:lo=hi=m*N+1
            else:
                lo=(m-j)*N+1;hi=(m+j+1)*N+1
                if 2*j+1 in flip:lo,hi=hi,lo
            row.extend([lo+u[i],hi+v[i]])
        yield [N*(2*m+1)+1-x for x in row] if high else row
