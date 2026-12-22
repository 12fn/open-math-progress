"""Untrusted candidate finder based on the alternating knot census."""
import json,regina as R,snappy,sys
K=json.load(open('kh.json'))
J=json.load(open('jones.json'))
targets={}
for line in open(sys.argv[1]):
 k=line.split()[0]
 a,c=J[k]
 if abs(c[0])>1 and abs(c[-1])>1:continue
 for x in [(a,tuple(c)),(-a-2*(len(c)-1),tuple(reversed(c)))]:
    targets.setdefault(x,set()).add(k)
def diagrams(n):
 if int(n)>=15:
    import gzip
    with gzip.open(snappy.__path__[0]+'/manifolds/HTWKnots/alternating.gz') as f:
        no=0
        while rec:=f.read(8):
            code=rec.hex().rstrip('0')
            if len(code)!=int(n):continue
            no+=1
            yield f'HTW{n}-{no}',R.Link.fromDT([2*(int(x,16) or 16) for x in code])
    return
 for name,s in snappy.HTLinkExteriors._connection.execute("select name,DT from HT_links_view where name like ?",("K"+n+"a%",)):
    yield name,R.Link.fromDT(s[3:].split('.')[0])
for n in sys.argv[2:]:
 for name,L in diagrams(n):
    for i in range(int(n)):
        L.change(L.crossing(i))
        j=L.jones()
        a,b=j.minExp(),j.maxExp()
        cand=targets.get((a,tuple(int(str(j[i])) for i in range(a,b+1,2))),[])
        if cand:
            M=snappy.Manifold('DT:['+L.dt().replace(' ',',')+']')
            try:vol=float(M.volume())
            except ValueError:vol=-1
            for k in sorted(cand):
                if K[k][0] and abs(vol-float(K[k][0]))>.0001:continue
                if vol>=0:
                    print(k,name,i,L.dt(),flush=True)
        L.change(L.crossing(i))
