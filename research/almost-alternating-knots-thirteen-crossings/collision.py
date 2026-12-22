"""An optional separate cross-check on the 12n_749 comparisons."""
import json,regina as R
from medial import medial,parse,Q,Kauffman
from verify import require
D=json.load(open('rows.json'))
W=json.load(open('planes.json'))
p=D['12n_749'][2]
L=R.Link.fromPD(p)
q=Q();f=Kauffman()
x=q.value(sum(p,[]),0);y=f.values(sum(p,[]),0)
print('original',x,sorted(y))
def renumber(a):
    # arcs numbered along the knot, starting on an incoming under-strand
    where={}
    for i,c in enumerate(a):
        for j,x in enumerate(c):where.setdefault(x,[]).append((i,j))
    new={};i,j=0,0
    while a[i][j] not in new:
        new[a[i][j]]=len(new)+1
        out=a[i][(j+2)%4]
        i,j=next(p for p in where[out] if p!=(i,(j+2)%4))
    require(len(new)==2*len(a),'one component')
    rows=[]
    for c in a:
        r=[new[x] for x in c]
        rows.append(r if r[2]%len(new)==(r[0]+1)%len(new) else r[2:]+r[:2])
    return rows
total=0
for v in (7,8):
    for l in open('b'+str(v)):
        k,r,E=parse(v,l)
        if k.split('/')[0]!='12n_749':continue
        order=W[str(v)+'-'+l.split()[2]]
        pd=medial(v,E,order)
        qp=q.value(pd,1);fp=f.values(pd,1)
        require(qp==x and not fp&y,'skein comparison')
        a=[pd[i:i+4] for i in range(0,len(pd),4)]
        a[0]=a[0][1:]+a[0][:1]
        A=R.Link.fromPD(renumber(a))
        eq=A.homflyAZ()==L.homflyAZ()
        A.reflect()
        eq=eq or A.homflyAZ()==L.homflyAZ()
        require(eq,"HOMFLY agreement expected")
        print(v,k,len(a),A.countComponents(),sorted(fp),'HOMFLY agreement',eq)
        total+=1
q.close();f.close()
print('compared',total)
require(total==14,'collision record count')
certificate=open('collisions.log').read().splitlines()
def test(row):
    require(row=='original '+str(x)+' '+str(sorted(y)),'wrong skein values')
test(certificate[0])
try:test(certificate[0].replace('1121','1120'))
except ValueError as e:print('rejected corrupted value',e)
else:raise ValueError('negative test failed')
