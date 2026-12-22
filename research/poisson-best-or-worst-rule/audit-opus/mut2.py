# Extra mutations: does the Newton certificate reject every false coefficient? Are all 202 cells sharp? 
import sys, os, tempfile, io, contextlib
sys.path.insert(0,'copy'); os.chdir(os.path.dirname(os.path.abspath(__file__)))
import check as c
def enc(vals):
    p='enc.tmp'; open(p,'w').write(' '.join(map(str,vals)))
    try:
        with contextlib.redirect_stdout(io.StringIO()): c.verify_enclosure(p)
        return 'ACCEPT'
    except ValueError as e: return 'reject: '+str(e)
base=[4,20,120,872,7536]
print('base',enc(base+[200000]))
for i in range(5):
    for s in (-1,1):
        v=base.copy(); v[i]+=s; print('coef',i,s,enc(v+[200000]))
for b in (70000,77000,78000,80000,90000,100000,150000): print('bound',b,enc(base+[b]))
rows=[tuple(map(int,s.split())) for s in open('copy/switches.txt')]
bad=0
for r,a in rows:
    for s in (-1,1):
        try:
            c.check_sign(r,a+s,-1); c.check_sign(r,a+s+1,1); bad+=1
        except ValueError: pass
print('single-unit row changes accepted:',bad,'of',2*len(rows))
