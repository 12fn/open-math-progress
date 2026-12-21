import sys,re
for f in sys.argv[1:]:
    last={}; first={}
    for line in open(f):
        p=line.split()
        if len(p)<14: continue
        k,N,r=int(p[0]),int(p[1]),int(p[2])
        d=dict(zip(p[3::2],p[4::2]))
        rec=(N,d['M-C='],d['b='],d['ratio='])
        last[r]=rec
        if N>=40 and r not in first: first[r]=rec
    print('==',f,'k=',k)
    for r in sorted(last):
        print('  class',r,' N=%d M-C=%s b=%s ratio=%s'%last[r],'   | at N~40: N=%d ratio=%s'%(first[r][0],first[r][3]) if r in first else '')
