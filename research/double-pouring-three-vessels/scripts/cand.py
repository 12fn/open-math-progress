import re,sys
W={}
for line in open('../data/a1_all.txt'):
    m=re.match(r'n=(\d+) U=(\d+):(.*)',line); n=int(m.group(1)); U=int(m.group(2)); s=set()
    for tok in m.group(3).split():
        if '-' in tok:
            a,b=map(int,tok.split('-')); s.update(range(a,b+1))
        else: s.add(int(tok))
    W[n]=(U,s)
cands={
 '2U':lambda n,U:2*U,
 '2U+(r-1)//2':lambda n,U:2*U+(n-5*U-1)//2,
 '2U+r//2':lambda n,U:2*U+(n-5*U)//2,
 '2U+1':lambda n,U:2*U+1,
 'round(n/3)':lambda n,U:round(n/3),
 '(2n)//5':lambda n,U:(2*n)//5,
}
for name,f in cands.items():
    for par in (1,0):
        bad=[n for n in sorted(W) if n%2==par and n>10 and f(n,W[n][0]) not in W[n][1]]
        tot=len([n for n in W if n%2==par and n>10])
        print(name,'odd' if par else 'even','fail',len(bad),'of',tot,bad[:30])
