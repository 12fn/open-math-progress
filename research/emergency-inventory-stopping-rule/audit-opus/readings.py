"""Exact counterexamples under the two readings that rescue the conjecture at the claimed parameters."""
from exact import *
# 1. only S2<=S1 allowed (the case the paper writes out)
false_stop('S2<=S1 class',q(1,'0.08','0.06',1,70,5,200,1,1),21,(0,24,10,24),0,cap=True,quiet=True)
# 2. literal Table 2 when S2>S1: (S2,F) has no exit, long-run cost h*S2, so F(S)=min(F_{S2<=S1}(S), h(S+1))
p=q(1,'0.13','0.022',1,'0.13',19,57,0,0); a=[min(F_exact(p,S,0,True)[0],Q(S+1)) for S in (1,2)]; c=policy_cost(p,0,5,None,None,0)
assert a[0]==2 and a[1]>=2 and c<2; print('literal Table 2 ranges: F(1)=',a[0],' F(2)=',float(a[1]),' but (0,5) without emergency orders costs',float(c),'EXACT PASS')
# 3. separate search of the cases S2<=S1 and S2>S1 (each with the first-stop rule), paper's own Table 7 parameters
for rat,r,le,win in [(3,'0.5',24,(0,23,12,25)),(3,'0.8',27,(0,26,13,27)),(5,'0.25',22,(0,20,10,24))]:
    p=q(5,r,1,1,100,10,10*rat,5,5); v=[F_exact(p,S,0,True)[0] for S in range(1,le+2)]
    assert all(x>y for x,y in zip(v,v[1:le])) and v[le]>v[le-1]; w=policy_cost(p,*win,0)
    # case S2>S1: F_gt(S)=F(S) whenever the joint optimum has S2>S1 or no emergency orders
    k=9 if r!='0.8' else 8; G=[F_exact(p,S,60) for S in range(1,k+2)]
    assert all(t is None or T>S for S,(g,s,(t,T)) in enumerate(G,1)); G=[g[0] for g in G]
    assert all(x>y for x,y in zip(G,G[1:k])) and G[k]>G[k-1] and min(G[k-1],v[le-1])>w
    print(f'Table 7 Ke/Ko={rat} mu/nu={r}: case S2<=S1 stops at {le} ({float(v[le-1]):.6f}), case S2>S1 stops at {k} ({float(G[k-1]):.6f}); {win} costs {float(w):.6f}. EXACT PASS')
# 4. large loss
false_stop('large loss',q(1,4,1,'0.05',200,5,120,'0.5','0.5'),4,(7,22,None,None),110,quiet=True)
false_stop('large loss, Ke/Ko=12',q(1,4,1,'0.05',100,5,60,'0.5','0.5'),4,(6,21,None,None),90,quiet=True)
# 5. the claimed instance does NOT refute the rule inside the class S2<=S1: it stops at 13, the global minimum
p=q(1,'0.1','0.1',1,50,4,29,1,8); v=[F_exact(p,S,0,True)[0] for S in range(1,15)]
assert all(a>b for a,b in zip(v,v[1:13])) and v[13]>v[12]==policy_cost(p,0,13,7,13,0); print('claimed instance, S2<=S1 class: first stop 13 at',float(v[12]),'EXACT PASS')
