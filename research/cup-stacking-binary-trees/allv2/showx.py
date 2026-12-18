# helper (untrusted, display only): print the tables computed by check.py
import sys, check
D=check.load_all(False); cm=int(sys.argv[1]) if len(sys.argv)>1 else 20; mm=int(sys.argv[2]) if len(sys.argv)>2 else 40; l=int(sys.argv[3]) if len(sys.argv)>3 else 1
Z,A,H,m0,Dd,HB=check.summary(D,cmax=cm,hmax=mm+1)
sym={'direct':'D','split':'S'}
print('l=%d c: '%l+''.join('%3d'%c for c in range(2,cm+1)))
for m in range(0,mm+1):
    print('m=%3d: '%m+''.join(('  '+sym.get(Z[(m,l,c)][0],str(Z[(m,l,c)][-1])) if (m,l,c) in Z else ('  .' if c<=m+2 else '   ')) for c in range(2,cm+1)))
for h in range(4,mm+2):
    miss=[t for t in range(h+1) if (h,t) not in A]
    if miss: print('T_%d missing depths:'%h, miss)
print('H',H,'D',Dd,'HB',HB,'m0',m0)
