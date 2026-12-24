"""For a fixed alpha: first and last n (of given parity) at which formula (7) fails. Certified: 'holds' by mode U with p<=F,
'fails' by mode L with p'>=F, thresholds in units of 1e-9 (dpA9 = dpA.cpp compiled with Q=10^9) (so that P(max>F)>alpha: failure under both readings of the rule)."""
import sys,subprocess
from files import data,out,exe,num
from stair import *
from normcert import Flow as _F, Qiv,ivf,iv,mp,zlow,lnlow
def zup(al):
    z=zlow(al,10**12)+Fr(3,10**12); assert Qiv(z).b<=ivf(al).a; return z
def Fiv(n,z): return (ivf(Fr(3,40))*lnlow(n)+ivf(Fr(7,10)*z)+1)*10**9
def Fup(n,al): return int(mp.ceil(Fiv(n,zup(al)).b))+1        # units 1e-9
def Flow9(n,al): return int(mp.floor(Fiv(n,zlow(al,10**12)).a))
def one(n,e,p,m): return num(subprocess.run([exe('dpA9'),'1'],input='%d %d %d %s\n'%(n,e,p,m),capture_output=True,text=True,check=True).stdout.split()[4])
def holds(lo,hi,e,al): return Fr(one(hi,e,Flow9(lo,al),'U'))<=al
def fails(n,e,al): return Fr(one(n,e,Fup(n,al),'L'))>al
def last(lo,hi,e,al):
    """largest failing n in [lo,hi], or None"""
    if holds(lo,hi,e,al): return None
    if lo==hi: assert fails(lo,e,al),('undecided',lo); return lo
    m=(lo+hi)//4*2+e; m=m if m<hi else hi-2; m=max(m,lo)
    r=last(m+2,hi,e,al); return r if r else last(lo,m,e,al)
def first(lo,hi,e,al):
    if holds(lo,hi,e,al): return None
    if lo==hi: assert fails(lo,e,al),('undecided',lo); return lo
    m=(lo+hi)//4*2+e; m=m if m<hi else hi-2; m=max(m,lo)
    r=first(lo,m,e,al); return r if r else first(m+2,hi,e,al)
if __name__=='__main__':
    al=Fr(sys.argv[1]); TOP=10**6; START=100      # usage: ranges.py 1/500|1/1000|1/200
    WANT={Fr(1,500):((2352,77488),(2119,80743)),Fr(1,1000):((1400,210576),(1277,210575)),Fr(1,200):((None,None),)*2}[al]
    for e in (0,1):
        g=[]; lo=START+e
        while lo<=TOP: hi=max(lo,min(int(lo*1.1)//2*2+e,TOP+e)); g.append((lo,hi)); lo=hi+2
        f=l=None
        for a,b in g:
            f=first(a,b,e,al)
            if f: break
        if f:
            for a,b in reversed(g):
                l=last(a,b,e,al)
                if l: break
        print('alpha',al,'parity',e,'range %d..%d'%(START+e,TOP+e),'first failure',f,'last failure',l,flush=True)
        assert (f,l)==WANT[e]
    print('ALL OK')
