"""Negative controls. Requires compiled cover for the kernel tests."""
from verify import *
from subprocess import run, PIPE, DEVNULL
import resource
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def rejects(fn,*args,why=None):
    try:fn(*args)
    except ValueError as exc:
        if why is not None: require(str(exc) in why,'unexpected failure '+str(exc))
        return
    raise AssertionError('corruption accepted')
for base,(n,m,d,g,p) in claims.items():
    E=read(base+'.edges')
    rejects(check,E+[E[0]],n,why=['simple'])
    # Seek a one-edge deletion that stays chemical and fails the spectral test.
    for k in range(len(E)):
        bad=E[:k]+E[k+1:]
        try:check(bad,n)
        except ValueError as e:
            if str(e) in ('singular','nonzero inverse diagonal'):
                print('rejected deletion',base,E[k],e)
                break
    else:raise AssertionError('no negative control')
    if p:
        R=read(base+'.rot')
        j=next(i for i in range(n) if len(R[i])==3)
        R[j].reverse()
        rejects(check,E,n,R,why=['Euler'])
rows=Path('cert/odd49.table').read_text().splitlines()
rows[0]=rows[0][:-1]+('j' if rows[0][-1]=='i' else 'i')
rejects(table,rows,why=['table product'])
# A duplicate has to be rejected even if it is a different labelling.
K=Path('k4').read_text().splitlines()
def cover(lines):
    return run(['./cover','4'],input=''.join(x+'\n' for x in lines),text=True,stdout=PIPE,stderr=DEVNULL)
require(cover(K).returncode==0,'positive control')
s=K[0].translate(str.maketrans('AB','BA'))
dup=''.join(''.join(sorted(s[i:i+2])) for i in range(0,len(s),2))
require(dup!=K[0] and cover([dup]).returncode==0,'relabel')
require(cover([K[0],dup]).returncode!=0,'duplicate accepted')
require(cover(['AA'+K[0][2:]]).returncode!=0,'loop accepted')
# Independent mass for k=4 from the recurrence, removing one row.
from fractions import Fraction
def mass(rows):
    h=cover(rows)
    require(h.returncode==0,'cover')
    return 24*6**4*sum(Fraction(int(t),int(a)) for a,t in [r.split() for r in h.stdout.splitlines()])
require(mass(K)==3240 and mass(K[:-1])!=3240,'omission undetected')
print('all mutations rejected')
