"""Exact refutation of CONJECTURES.md item 1: G(7,S)<G(6,S) for S=12..15 on the claimed instance."""
from exact import *
p=q(1,'0.1','0.1',1,50,4,29,1,8)
for S in (12,13,14,15):
    a,b=cert_any(p,6,S,30,False),cert_any(p,7,S,30,False)
    assert b[0]<a[0] and policy_cost(p,6,S,*a[1],0)==a[0] and policy_cost(p,7,S,*b[1],0)==b[0]
    print(f'S={S}: G(6,S)={float(a[0]):.9f} at {a[1]}  G(7,S)={float(b[0]):.9f} at {b[1]}  EXACT PASS'); 
    if S==13: print('   ',a[0],'>',b[0])
