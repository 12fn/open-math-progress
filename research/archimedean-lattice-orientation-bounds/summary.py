import json,math,sys
d={}
for f in sys.argv[1:]:
    l=open(f).read().splitlines()
    for i in range(0,len(l),3):
        n,m=l[i].split()
        d.setdefault(n,{})[m]=(math.ceil if m=='U' else math.floor)(float(l[i+2])*1e6)
print(json.dumps(d,indent=1))
