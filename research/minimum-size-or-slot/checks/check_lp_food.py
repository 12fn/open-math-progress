"""LP values of the best yield at given food levels, against cert.cpp: two local maxima, and the three maturity lengths of the non-monotone example."""
import sys,os
if not __debug__: sys.exit("refuses to run under python -O")
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from check_lp import lp
bad=0
for k,phi,m,xb,r,h,f,A,want in((8.7861,23.077,.54465,.01,87.025,.53928,.565,8,.633306),(8.7861,23.077,.54465,.01,87.025,.53928,.57,8,.630975),(8.7861,23.077,.54465,.01,87.025,.53928,.5816,8,.638812),
  (.2,.3,.2,0,156,.003,.945796,25,.0886348),(.2,.3,.38,0,156,.003,.98075,25,.0500536),(.2,.3,.48,0,156,.003,.99231,25,.00548169)):
    e=[]
    for n in(1500,3000,6000):
        q,p,sw=lp(k,phi,m,xb,r*f,f,A=float(A),n=n); Y=q*(1-h*f/(1-f))/f; e.append(Y/want-1)
    print("m=%.5g f=%.6f LP Y=%.7g pattern %s sizes %s ; other program %.7g ; relative differences for n=1500,3000,6000: %s"%(m,f,Y,p,[round(float(x),4) for x in sw],want,["%.1e"%x for x in e])); bad+=abs(e[-1])>2e-3
assert bad==0
