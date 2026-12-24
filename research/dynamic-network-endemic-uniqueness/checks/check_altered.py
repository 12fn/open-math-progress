# Changes one thing at a time in temporary copies of the certificates or of a statement, and requires that the exact checkers then stop with an
# AssertionError. The unchanged copies must pass. The files in ../data and the programs here are not touched.
import sys
if sys.flags.optimize: raise SystemExit('refuse -O')
import json,os,shutil,subprocess,tempfile
from fractions import Fraction as Fr
here=os.path.dirname(os.path.abspath(__file__));data=os.path.join(here,'..','data')
def bump(o,key,i,by):                    # add an integer to a coefficient
    t=o[key][i];t[-1]=str(int(t[-1])+by)
def scale(o,i,f): t=o['lam'][i];t[-1]=str(Fr(t[-1])*f)
def mid(o,key): return len(o[key])//2
def big(o): return max(range(len(o['lam'])),key=lambda i:Fr(o['lam'][i][-1]))
CERT=[ # name, checker, file, change
 ('coefficient of T in lamk0','check_nonexist.py','lamk0.json',lambda o:bump(o,'T',mid(o,'T'),1)),
 ('coefficient of C in critk','check_nonexist.py','critk.json',lambda o:bump(o,'C',mid(o,'C'),1)),
 ('coefficient of T, k^2 or higher, in critk','check_nonexist.py','critk.json',lambda o:bump(o,'T',max(i for i,t in enumerate(o['T']) if t[3]==2),1)),
 ('largest multiplier of lamk0 doubled','check_nonexist.py','lamk0.json',lambda o:scale(o,big(o),2)),
 ('largest multiplier of lamk1 made negative','check_nonexist.py','lamk1.json',lambda o:scale(o,big(o),-1)),
 ('coefficient of J in uniq2','check_uniq2.py','uniq2.json',lambda o:bump(o,'J',mid(o,'J'),1)),
 ('coefficient of E in uniq2','check_uniq2.py','uniq2.json',lambda o:bump(o,'E',mid(o,'E'),1)),
 ('largest multiplier of uniq2 doubled','check_uniq2.py','uniq2.json',lambda o:scale(o,big(o),2)),
 ('largest multiplier of lamx made negative','check_bifcert.py','lamx.json',lambda o:scale(o,big(o),-1)),
 ('coefficient of G in crit','check_bifcert.py','crit.json',lambda o:bump(o,'G',mid(o,'G'),1)),
 ('coefficient of W in bifw','check_bifcert.py','bifw.json',lambda o:bump(o,'W',mid(o,'W'),1)),
]
STAT=[ # name, checker, old text, new text
 ('statement: N0 = 10^15 is enough','check_n0.py','N0=I(3)*10**15','N0=I(1)*10**15'),
 ('statement: with recovery the majorant stays at or below 1','check_remark.py','1-t_+e_<0','1-t_+e_>=0'),
 ('statement: T > 0 also without using R0 <= 1 (no multipliers of C)','check_nonexist.py','else: addmul(S,l,a,C,1)','else: pass'),
 ('statement: n = 2 without using the equation E = 0','check_uniq2.py',"for (nm,m),l in mult(o['lam'],True).items():","for (nm,m),l in [((q,z),w) for (q,z),w in mult(o['lam'],True).items() if q!='E']:"),
]
def go(prog,d,folder=here):
    env=dict(os.environ,DATA_DIR=d,PYTHONOPTIMIZE='',PYTHONDONTWRITEBYTECODE='1');q=subprocess.run([sys.executable,'-B',os.path.join(folder,prog)],env=env,capture_output=True,text=True,timeout=600)
    return q.returncode,(q.stderr.strip().split('\n') or [''])[-1]
n=0
with tempfile.TemporaryDirectory() as tmp:
    d=os.path.join(tmp,'data');shutil.copytree(data,d)
    for p in ('check_nonexist.py','check_uniq2.py'): assert go(p,d)==(0,''),('unchanged copy does not pass',p)
    for name,prog,f,change in CERT:
        with open(os.path.join(data,f)) as h: o=json.load(h)
        old=json.dumps(o);change(o);assert json.dumps(o)!=old,'nothing changed'
        with open(os.path.join(d,f),'w') as h: json.dump(o,h)
        c,m=go(prog,d);assert c==1 and m.startswith('AssertionError'),('NOT REJECTED',name,c,m)
        n+=1;print('rejected by %s: %s'%(prog,name),flush=True);shutil.copy(os.path.join(data,f),os.path.join(d,f))
    for f in os.listdir(here):
        if f.endswith('.py'): shutil.copy(os.path.join(here,f),tmp)
    for name,prog,a,b in STAT:
        with open(os.path.join(here,prog)) as h: s=h.read()
        assert s.count(a)==1,('text not found once',prog,a)
        with open(os.path.join(tmp,prog),'w') as h: h.write(s.replace(a,b))
        c,m=go(prog,d,tmp);assert c==1 and m.startswith('AssertionError'),('NOT REJECTED',name,c,m)
        n+=1;print('rejected by %s: %s'%(prog,name),flush=True);shutil.copy(os.path.join(here,prog),tmp)
assert n==len(CERT)+len(STAT)==15;print('ALL OK: %d altered certificates or statements rejected'%n)
