"""Program A: beta(n,alpha) rounded up to 1e-4, by bisection (low states given up below -14 sqrt t). Writes betatab.txt (even n) and betatab_odd.txt (odd n, S_n=+1) to build/out.
Rule: the bisection uses "at least"; the least b for ">" is the same number. Rounded values; check_beta.py confirms each with program B."""
from fractions import Fraction as Fr
from stairG import dp
from files import out
als=['1/2','3/10','1/5','1/10','1/20','1/50','1/100','1/1000','1/100000','1/10000000','1/10000000000']
for fn,ns in (('betatab.txt',[100,300,1000,3000,10000,30000,100000,300000,1000000]),('betatab_odd.txt',[101,151,301,1001,3001,10001,30001,100001])):
    st={(n,a):[5000,75000] for n in ns for a in als}
    while max(h-l for l,h in st.values())>1:
        ks=[k for k in st if st[k][1]-st[k][0]>1]; ms=[sum(st[k])//2 for k in ks]
        for k,m,r in zip(ks,ms,dp([(n,n%2,m*100) for (n,a),m in zip(ks,ms)])): st[k][1 if Fr(r)<=Fr(k[1]) else 0]=m
    assert all(5001<h<75000 for l,h in st.values())
    with open(out(fn),'w') as f:
        for (n,a),(l,h) in st.items(): f.write('%d %s %.4f\n'%(n,a,h/1e4))
    print('n',*als)
    for n in ns: print(n,*['%.4f'%(st[n,a][1]/1e4) for a in als])
print('ALL OK')
