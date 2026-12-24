"""Staircase certificates that R_n(F(n,alpha))<=alpha on alpha in [ALMIN,1/2], n in blocks (nlo..nhi], by program A.
Step: p/10^6<=F(nlo,al); r=R_nhi(p/10^6) (upper bound)<=al' <al  =>  for n in block, alpha in [al',al]: R_n(F(n,alpha))<=R_nhi(F(nlo,al))<=al'<=alpha.
All blocks advance together, one batch of DPs per round. Used by small.py and mid.py."""
import sys,subprocess
from fractions import Fraction as Fr
from normcert import Flow
from files import exe,out,num
D=10**12   # up() leaves a relative slack 3e-9 and 1e-11, so that program B can confirm every line rigorously
def up(r): x=(Fr(r)*(1+Fr(3,10**9))+Fr(1,10**11))*D; return Fr(-(-x.numerator//x.denominator),D)
def dp(jobs,nt=4,prog='dpA'):
    o=subprocess.run([exe(prog),str(nt)],input='\n'.join('%d %d %d U'%j for j in jobs)+'\n',capture_output=True,text=True,check=True).stdout.split('\n')
    res=[num(l.split()[4]) for l in o if l]; assert len(res)==len(jobs); return res
def run(blocks,almin,fn):
    """blocks: list of (nlo,nhi,end) ; nlo is where F is taken, nhi where the risk is taken"""
    st=[(b,Fr(1,2)) for b in blocks]; bad=[]; f=open(out(fn),'a')
    while st:
        jobs=[(b[1],b[2],Flow(b[0],al)) for b,al in st]; rs=dp(jobs); ns=[]
        for (b,al),j,r in zip(st,jobs,rs):
            a2=up(r)
            if a2>=al: bad.append((b,float(al),r)); continue
            f.write('%d %d %d %s %d %s %s\n'%(b+(al,j[2],r.hex(),a2)))
            if a2>almin: ns.append((b,a2))
        st=ns
    f.close(); return bad
