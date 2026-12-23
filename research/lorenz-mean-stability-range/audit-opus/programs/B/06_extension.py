"""Referee: exact proofs for larger regions with other multipliers; same Bernstein prover as 02."""
import importlib,sys,time

from fractions import Fraction as F
from polys import *
Q=Rational
B2=importlib.import_module('02_bernstein'); f=F
U=lambda a,c:('aff',f(a),f(c))
def go(name,a,c,Rex,bs,ms,sub=None):
    t0=time.time(); cs=build(2*s*a*(x-1),1+c*(1-x),Rex); 
    assert cs['G'] is not None
    r=B2.region(name,cs,(bs,U(*ms),U(0,1))); print(name,'->','PROVED' if r else 'NOT PROVED','%.0fs'%(time.time()-t0),flush=True); return r
dr=-2*(b+1)*m/(b*(b+6)); rl=-(Q(38,100)+Q(166,1000)*b)*m/b
which=sys.argv[1:] 
ok=[]
if not which or 'A' in which:
    ok.append(go('A1: 1/10<=b<=1/4, m<=7/5',Q(1,2),1,dr,U(f(99,1000),f(1,4)),(0,f(7,5))))
if not which or 'D' in which:
    ok.append(go('D1: 1/10<=b<=3/20, 7/5<=m<=15',Q(1,2),3,rl,U(f(1,10),f(3,20)),(f(7,5),15)))
    ok.append(go('D2: 3/20<=b<=1/3, 7/5<=m<=15',Q(1,2),Q(5,2),rl,U(f(3,20),f(1,3)),(f(7,5),15)))
    ok.append(go('D3: 1/3<=b<=8/3, 7/5<=m<=15',0,2,rl,U(f(1,3),f(8,3)),(f(7,5),15)))
if not which or 'E' in which:
    # b=8/3, sigma<=60: m<=60/(11/3)-1=169/11 ; b is boxed to the degenerate point by a harmless thin range
    ok.append(go('E: b=8/3, sigma<=60',0,1,-Q(816,1000)*m/b,U(f(8,3),f(8,3)),(0,f(169,11))))
if not which or 'B' in which:
    for lo_,hi_,rho in ((38,75,Q(-5,2)),(70,190,-6),(188,307,-10),(306,500,Q(-29,2))):
        ok.append(go('B: %d<=b<=%d, sigma<=3(b+1)'%(lo_,hi_),Q(-1,2),Q(-3,4),rho*m/b,U(lo_,hi_),(0,2)))
print('ALL',all(ok))
