from pathlib import Path
def save(tag,cols):
    Path('cert/'+tag+'.txt').write_text(''.join(' '.join(map(str,w))+'\n' for w in zip(*cols)))

def rot(x,t,n):
    return x if x>=n-n%3 else x-x%3+(x+t)%3

def pack(q):
    v=2*q+1
    for j,line in enumerate(Path(f'seeds/power{q}.txt').read_text().splitlines()):
        xs=list(map(int,line.split()))
        rows=[(r+3*j+q-12)%q for r in range(q)]
        for t in range(3):
            col=[None]*v
            for r,y in enumerate(rows):
                for x in xs[2*r:2*r+(3 if r==q-1 else 2)]:
                    col[rot(x,t,v)]=rot(y,t,q)
            yield col
    if q==13:
        for b in [0,1]:
            yield [12 if (a:=(x//3-b)%9)==0 else 3*((a-1)//2)+x%3 for x in range(v)]

def original():
    p=31
    H=[i for i in range(1,p) if i**5%p==1]
    r={h*x**5%p:x**5%p for h in H for x in range(p)}
    for a in range(p):
        yield [(a+11*h*r[(x-a)%p])%p for h in H for x in range(p)]
    for s in list(range(1,p))*4+[0]*3:
        yield [(x+j*s)%p for j in range(1,6) for x in range(p)]
if __name__=='__main__':
    for q in (12,13):
        save('P'+str(q),pack(q))
    save('C31',original())

def cyclo(p,B,c):
    K=sorted({pow(x,5,p) for x in range(1,p)})
    for a in range(p):
        out=[None]*(5*p)
        for j,h in enumerate(B):
            out[j*p+a]=a
            for k in K:
                for x in B:
                    out[j*p+(a+h*k*x)%p]=(a+h*k*c)%p
        yield out
    for b in range(4):
        for s in range(int(b==0),p):
            yield [(x+j*s+b*j*j)%p for j in range(1,6) for x in range(p)]
if __name__=='__main__':
    for p,B,c in [(31,[1,2,4,8,16],11),(61,[1,33,5,16,8],52)]:
        save('D'+str(p),cyclo(p,B,c))
def five():
    import json
    p,w=json.loads('['+Path('seeds/five.txt').read_text().replace('] [','],[')+']')
    def r(i,t):
        return 1+(i-1)//4*4+(i-1+t)%4 if i else 0
    for t in range(4):
        for i in range(6):
            yield [r(w[p[r(x,t)]][i],-t) for x in range(25)]
if __name__=='__main__':save('D5',five())

def framed(n, path=None):
    import json
    d=json.loads(Path(path or f'seeds/T{n}.json').read_text())
    blocks,R,S,Z=(d[a] for a in ('blocks','rows','S','Z'))
    m=n+5
    def plus(x,y,k=1):
        if n not in (27,39,51):return (x+k*y)%n
        p=n//3
        a,b=x%p,y%p
        return p*((x//p+k*(y//p))%3)+((a%3+k*(b%3))%3+3*((a//3+k*(b//3))%3) if p==9 else (a+k*b)%p)


    for t in range(5):
        for a in range(n):
            col=[None]*(5*m)
            extra=5*n
            for i,(b,r) in enumerate(zip(blocks,R)):
                row=plus(r,a) if r<n else r
                for x,y in b:
                    col[(y+t)%5*n+plus(x,a)]=row
                if len(b)==4:
                    col[extra]=row
                    extra+=1
            yield col
    W=iter(five())
    for u in range(5):
        for v in range(5):
            if not u and not v:continue
            if 'perms' in d:
                offsets=[plus(p[(v+u*j)%5],Z[u]) for j,p in enumerate(d['perms'])]
                if 'lastshift' in d and u==0 and v>=3:
                    offsets=[plus(p[v],d['lastshift']) for p in d['perms']]
                if 'replacement' in d and (u,v)==(0,1):offsets=[d['replacement']]*5
            else:
                offsets=[plus(S[((v+u*j)*d['coef'][j])%5],Z[u]) for j in range(5)]
            yield [plus(x,b,-1) for b in offsets for x in range(n)]+[n+x for x in next(W)]
if __name__=='__main__':
    for path in sorted(Path("seeds").glob("T*.json")):
        n=int(path.stem[1:])
        save("D"+str(n+5),framed(n))

def paired25():
    data,b,R=[list(map(int,r.split())) for r in Path('seeds/pair25.txt').read_text().splitlines()]
    def add(*xs):
        return sum(x%5 for x in xs)%5+5*(sum(x//5 for x in xs)%5)
    def mul(x,a):
        return (x%5*a)%5+5*((x//5*a)%5)
    B=[list(zip(data[:5],range(5)))]
    for i in range(4):
        h,d,*c=data[5+6*i:11+6*i]
        t=i//2+1
        B.append([(d,0 if h else t)]+[(add(d,mul(x,1 if h else -1)),t if h else 0) for x in c])
    for ii,sign in enumerate((1,-1)):
        for a in range(25):
            col=[None]*125
            for k in range(5):
                for i,g in enumerate(B):
                    row=add(R[5*ii+i],a,k)
                    for x,y in g:
                        col[25*((sign*(y+k))%5)+add(x,a,k)]=row
            yield col
    for s in range(1,25):
        w=(2*(s//5))%5+5*(s%5)
        yield [add(x,w,mul(s,j)) for j in range(5) for x in range(25)]
    for i,h in enumerate(b):
        w=5 if h<5 else 1
        for a in range(5):
            for k in range(5):
                yield [add(x,R[10+5*i+a],mul(h,(j+k)**2),mul(w,a*(j+k))) for j in range(5) for x in range(25)]
if __name__=='__main__':save("D25",paired25())

def plane21():
    d=[list(map(int,r.split())) for r in Path('seeds/plane21.txt').read_text().splitlines()]
    for a in range(21):
        col=[None]*105
        for j,t in enumerate(d):
            col[21*j+a]=a
            for i in range(4):
                for x in range(21):
                    if t[1+i]>>x&1:col[21*j+(a+x)%21]=(a+t[5+i])%21
        yield col
    H=['000000','001122','010221','012012','022101','021210']
    for b in range(2):
        for k in range(6):
            for s in range(7):
                if (b,k,s)==(0,0,0):continue
                v=[(7*int(H[j+1][k])+15*(s*(j+1)+b*d[j][0])+19*((b,k,s)==(1,0,0)))%21 for j in range(5)]
                yield [(x-y)%21 for y in v for x in range(21)]
if __name__=='__main__':save('D21',plane21())

def plane26():
    d=[list(map(int,r.split())) for r in Path('seeds/plane26.txt').read_text().splitlines()]
    for a in range(26):
        col=[None]*130
        for j,t in enumerate(d):
            col[26*j+a]=a
            for i in range(5):
                for x in range(26):
                    if t[1+i]>>x&1:col[26*j+(a+x)%26]=(a+t[6+i])%26
        yield col
    codes=[1,2,3,5,4]
    for k in range(8):
        for s in range(13):
            if (k,s)==(0,0):continue
            v=[(13*bin(codes[j]&k).count('1')+14*(s*(j+1)+(k==1)*d[j][0])+19*((k,s)==(1,0)))%26 for j in range(5)]
            yield [(x-y)%26 for y in v for x in range(26)]
if __name__=='__main__':save('D26',plane26())

def paired20():
    import json
    data=json.loads(Path("seeds/pair20.json").read_text())
    def add(x,y):
        return (x+y)%5+5*((x//5)^(y//5))
    def neg(x):
        return (-x)%5+5*(x//5)
    for v in range(2):
        for a in range(20):
            col=[None]*100
            for i in range(4*v,4*v+4):
                g,*points=data['data'][11*i:11*i+11]
                for k in range(5):
                    d=add(a,g*k%5)
                    row=add(d,neg(data['shifts'][i]))
                    for x,y in zip(points[::2],points[1::2]):
                        col[20*((y+k)%5)+add(x,d)]=row
            yield col
    for i in range(12):
        for s in range(5):
            if i+s:
                yield [add(x,neg((data['b'][i]*s*s+j*s+data['C'][i][j])%5+5*data['T'][i][j])) for j in range(5) for x in range(20)]
if __name__=='__main__':save('D20',paired20())

def single(n):
    import json
    d=json.loads(Path(f'seeds/U{n}.json').read_text())
    for a in range(n):
        for b in range(5):
            col=[None]*(5*n+5)
            for i,(r,B) in enumerate(zip(d['rows'],d['blocks'])):
                row=(r+a)%n if r<n else n
                for x,j in B: col[(x+a)%n+n*((j+b)%5)]=row
                if len(B)==4:col[5*n+i]=row
            yield col
    for z in d['Z']:
        yield [(x-z)%n for x in range(n)]*5+[n]*5

if __name__=='__main__':
    for path in sorted(Path("seeds").glob("U*.json")):
        n=int(path.stem[1:])
        save("C"+str(n+1),single(n))

