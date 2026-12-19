# Independent checker: rebuild a(bP2 v O_m) from scratch, read labelling, check.
import json, sys, itertools
def graph(a,b,m):
    E=[]
    for c in range(a):
        for i in range(b):
            E.append(((c,'u',i),(c,'v',i)))
            for j in range(m):
                E.append(((c,'u',i),(c,'x',j))); E.append(((c,'v',i),(c,'x',j)))
    return E
d=json.load(open(sys.argv[1])); a,b,m=d['a'],d['b'],d['m']
E=graph(a,b,m); q=len(E); assert q==a*b*(2*m+1)
lab={}
for k,v in d['labels'].items():
    p=k.split(','); e1=(int(p[0]),p[1],int(p[2])); e2=(int(p[3]),p[4],int(p[5]))
    key=frozenset([e1,e2]); assert key not in lab; lab[key]=v
Es={frozenset(e) for e in E}
assert set(lab)==Es, "edge set mismatch"
assert sorted(lab.values())==list(range(1,q+1)), "not bijection"
s={}
for e,v in lab.items():
    for x in e: s[x]=s.get(x,0)+v
for e in E: assert s[e[0]]!=s[e[1]], ("conflict",e)
print(sys.argv[1], "OK q=",q,"colours",sorted(set(s.values())))
