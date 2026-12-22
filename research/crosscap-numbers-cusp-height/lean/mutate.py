"""Altered data must make the corresponding Lean theorem fail."""
from pathlib import Path
from subprocess import run,PIPE,STDOUT
P=Path(__file__).resolve().parent
def test(text):
    return run(['lean','-j1','-M1500','--stdin'],input=text,text=True,cwd=P,stdout=PIPE,stderr=STDOUT)
def rejected(text,what):
    r=test(text)
    if r.returncode==0 or 'error:' not in r.stdout or 'decide' not in r.stdout:
        raise RuntimeError(r.stdout)
    print('rejected',what)
for name in ['States.lean','Table.lean']:
    s=(P/name).read_text()
    r=test(s)
    if r.returncode:raise RuntimeError(r.stdout)
    print(name,'accepted')
    if name=='States.lean':
        for w in ['circles11','circles12']:
            i=s.index('[[1,',s.index('def '+w))
            rejected(s[:i]+'[[0,'+s[i+4:],w+' with a wrong label')
    else:
        for a,b in [('Witness p12671 3951','Witness p12671 3950'),
                    ('⟨12113,2,3,8956836⟩','⟨12113,2,3,5956836⟩')]:
            if s.count(a)!=1:raise ValueError(a)
            rejected(s.replace(a,b),b)
