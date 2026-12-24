"""usage: same.py FOLDER : the files made again in FOLDER must agree with the published ones in data/. Hexadecimal numbers may differ by 1e-9 relative
(the order of a long sum in numpy depends on the processor), everything else must be equal."""
import os,sys
from files import data,num
bad=[]; k=0
for f in 'cert_small cert_mid_0 cert_mid_1 cert_fail cert_G_small_0 cert_G_small_1 cert_G_mid_0 cert_G_mid_1 free_table free7 freeB freeG_table freeGB betatab betatab_odd'.split():
    a=data(f+'.txt').read().split(); b=open(os.path.join(sys.argv[1],f+'.txt')).read().split()
    ok=len(a)==len(b)>0 and all(x==y or ('0x' in x and '0x' in y and abs(num(x)-num(y))<=1e-9*num(x)+1e-40) for x,y in zip(a,b)); print(f,len(a),'equal' if a==b else 'equal up to rounding' if ok else 'DIFFERENT'); k+=1
    if not ok: bad.append(f)
assert k==15 and not bad,bad; print('ALL OK')
