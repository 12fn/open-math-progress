import sys
from lift import safe
# n = 0 mod 8 in (5U, 6.25U): which odd b make (2,b,n-2-b) M-safe?  print offsets relative to 3n/10 and n/5
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for n in range(lo,hi+1,8):
    M=0
    while 5*2**(M+1)<n: M+=1
    U=2**M
    if n>=6.25*U: continue
    e=0
    while n%(2**(e+1))==0: e+=1
    good=[b for b in range(1,n//2,2) if safe((2,b,n-2-b),M)]
    print(n,'e',e,'U',U,'3n/10=%.1f'%(3*n/10),'n/5=%.1f'%(n/5),good[:14])
