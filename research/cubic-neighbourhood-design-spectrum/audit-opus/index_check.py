import glob,os,collections
M=(1<<64)-1
idx=collections.defaultdict(list)
for l in open('../index.txt'):
    p=l.split()
    assert p[0]=='OK',l
    idx[p[1]].append((int(p[2]),int(p[3]),p[4],int(p[5])))
files=sorted(glob.glob('../census/g?-????'))
tot=0;bad=0;nodes=0;cnt=collections.Counter()
for f in files:
    key='census/'+os.path.basename(f)
    lines=open(f).read().split('\n')
    assert lines[-1]==''; lines=lines[:-1]
    ivs=sorted(idx.pop(key))
    exp=[(a,min(a+200,len(lines))) for a in range(0,len(lines),200)]
    if [(a,b) for a,b,_,_ in ivs]!=exp: print('INTERVAL MISMATCH',key); bad+=1; continue
    for a,b,h,nn in ivs:
        x=0
        for l in lines[a:b]:
            v=list(map(int,l.split())); assert len(v)==28
            for u in v: x=((x^u)*1099511628211)&M
        if '%016x'%x!=h: print('HASH MISMATCH',key,a,b); bad+=1
        nodes+=nn
    tot+=len(lines); cnt[os.path.basename(f)[:2]]+=len(lines)
print('files',len(files),'graphs',tot,dict(cnt),'nodes',nodes,'leftover index keys',list(idx)[:5],'bad',bad)
