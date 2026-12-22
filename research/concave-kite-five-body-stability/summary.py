"""Check uniform sub-strips and compress the CSV by A column. All integers."""
import csv
if not __debug__: raise RuntimeError('run without optimization')
D=10**12
n=2048
bins=[[[] for _ in range(n)] for _ in range(2)]
with open('cover.csv') as f:
    rows=csv.reader(f)
    assert next(rows)==['newton','stable','A0','A1','t0','t1']
    for row in rows:
        N,s,l,r,x,y=map(int,row)
        assert l*n%D==r*n%D==0 and 0<=l<r<=D and 0<=x<y<=D
        for i in range(l*n//D,r*n//D): bins[N][i].append((x,y,s))
def merged(col):
    out=[]
    for l,r,s in sorted(col):
        assert not out or l>=out[-1][1]
        if out and l==out[-1][1] and s==out[-1][2]:out[-1][1]=r
        else:out.append([l,r,s])
    return out
def check(N,i,col):
    if N:
        assert col[0][0]==0 and col[0][2] and col[0][1]>=28*D//10000
        assert col[-1][1]<18*D//1000
        if i==1537: assert col[-1][1]<=3554687500
    else:
        assert any(s and l<=15*D//1000 and r>=19*D//1000 for l,r,s in col)
        assert all(r<=29*D//1000 or l>=8*D//10 for l,r,s in col)
    if i*8<n:
        assert any(s and l<=D//10000 and r>=11*D//1000 for l,r,s in col)
def terms(col):
    return ' '.join(('S' if s else '?')+f'[{l},{r}]' for l,r,s in col)
with open('columns.csv','w') as f:
    wr=csv.writer(f)
    wr.writerow(['newton','i','stable','t0','t1'])
    for N in (1,0):
        print('Newton' if N else 'Printed','(t endpoints times 10^12)')
        for i in range(n):
            col=merged(bins[N][i])
            check(N,i,col)
            for l,r,s in col:wr.writerow([N,i,s,l,r])
            if i in [0,118,236,472,682,946,1182,1655,2010,2047]:print(i,terms(col))
        print('far i range',[(min(ids),max(ids)) if (ids:=[i for i,q in enumerate(bins[N]) if any(l>=D//25 for l,r,s in q)]) else 'empty'])
