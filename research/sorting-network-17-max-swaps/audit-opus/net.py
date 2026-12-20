import json,sys
d=json.load(open('../sources/Sort_LS_17_71_12.json'))
nw=d['nw']; assert d['N']==17 and len(nw)==71
assert all(0<=a<b<17 for a,b in nw)
# greedy layering (ASAP) depth
lvl=[0]*17; D=0
for a,b in nw:
    l=max(lvl[a],lvl[b])+1; lvl[a]=lvl[b]=l; D=max(D,l)
print("comparators",len(nw),"depth(ASAP)",D)
with open('net.h','w') as f:
    f.write("static const int NC=%d; static const int A[]={%s}; static const int B[]={%s};\n"%(len(nw),",".join(str(a) for a,b in nw),",".join(str(b) for a,b in nw)))
