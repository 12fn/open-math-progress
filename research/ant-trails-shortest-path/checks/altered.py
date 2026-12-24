"""Altered statements and altered certificates. Each entry changes one line of a check program (in a temporary folder) and runs it.
The changed program must stop with a failed assertion. If it still passes, or stops for any other reason, this program fails.
usage: altered.py [NUMBER]"""
import os, subprocess, sys, tempfile
if not __debug__: sys.exit("refuses to run under -O")
here=os.path.dirname(os.path.abspath(__file__))
CASES=[  # what is altered, program, arguments, old text, new text
 ("certificate: the end time 100 instead of 4640","cert_I.py",[],'10**20,6000,4640,','10**20,100,100,'),
 ("certificate: scent 1e3 instead of 1e20 on the edge pair","cert_I.py",[],'(I(1,2),I(1,10**4),10**20,','(I(1,2),I(1,10**4),10**3,'),
 ("certificate: a rate of decay 1-r at least 8 times too large","cert_I.py",[],'(I(1,8),I(1,4),I(1,2),I(3,4))','(I(6),I(8))'),
 ("statement I1: rate 1-(1-delta)^2/3 instead of 1-(1-delta)^2/16","check_I1.py",["1"],"r=1-eps**2/16","r=1-eps**2/3"),
 ("statement J: the edge pair may lose a tenth of the ants at x","check_I.py",[],"m=dict(one); m['a']","m=dict(one); m['x']=D('.9'); m['a']"),
 ("statement B: steady states on worse paths are stable too","check_AB.py",["1","30"],"assert lam>1;","assert lam<1;"),
 ("statement A: a steady state with the backward scent put in wrongly","check_AB.py",["1","30"],"z[E.index((x,y))]=(f*s+b*M/s)/K","z[E.index((x,y))]=(f*s+b*s)/K"),
 ("inequality (C.1): right side doubled","check_C.py",["1","60"],"(f*mu-arrd)/(f*mu); assert","(f*mu-arrd)/(f*mu); rhs*=2; assert"),
 ("inequality (D.7): wrong sign of the correction of order 1-delta in W","check_D2.py",["1","20","20"],"W+=eps*(fj[j]","W-=eps*(fj[j]"),
 ("inequality (E.4): the weight of the total scent at s wrong by 5 percent","check_E.py",["1","40"],"-out/(b*mu)-inn","-1.05*out/(b*mu)-inn"),
 ("inequality (F.2): one weight wrong by 2 percent","check_F.py",["1"],"return x1/w+x2/wt","return 1.02*x1/w+x2/wt"),
 ("model: 2 percent of the backward scent lost","check_F.py",["1"],"P[i][e]+eps*(F[i][e]+B[i][e+1])","P[i][e]+eps*(F[i][e]+.98*B[i][e+1])"),
 ("speed: exponent 2j/(Ga+2j) with Ga too large by one percent","check_F.py",["1"],"G=4/eps+2*(k-1)+2*j","G=4.04/eps+2*(k-1)+2*j"),
 ("statement L: the losses may be three times larger","check_lossy.py",[],"1-q/N(12), 1-q/N(10)","1-q/N(4), 1-q/(N(10)/3)"),
 ("statement L: 2 percent of the ants extra lost at x","check_lossy.py",[],"m*a*pv, m*c*bv","D('.98')*m*a*pv, m*c*bv"),
 ("statement N: the growth A-1 may be four times larger","check_mult.py",[],"q/(4*L)                      #","q/L                          #"),
 ("statement N: 2 percent of the ants walking back lost at x","check_mult.py",[],"fl[e]+=w; H[e[0]]+=w","fl[e]+=w; H[e[0]]+=w*D('.98') if e[0]=='x' else w"),
 ("model: wrong backward arrival at x","check_llc.py",[],"(b_[1]+b_[2],mx*b_[3])","(b_[1]+b_[2],mx*b_[2])"),
]
only=[int(sys.argv[1])] if len(sys.argv)>1 else range(1,len(CASES)+1)
with tempfile.TemporaryDirectory() as T:
    for n in only:
        what,prog,args,old,new=CASES[n-1]; s=open(os.path.join(here,prog)).read(); assert s.count(old)==1,("text to alter not found exactly once",prog,old)
        f=os.path.join(T,prog); open(f,"w").write(s.replace(old,new))
        r=subprocess.run([sys.executable,f]+args,capture_output=True,text=True); last=(r.stderr.strip().split("\n") or [""])[-1]
        assert r.returncode!=0 and last.startswith("AssertionError"),("NOT NOTICED",what,r.returncode,r.stdout[-300:],last)
        print("rejected %2d: %s"%(n,what),flush=True)
print("%d altered statements or certificates, all rejected"%len(list(only))); print("ALL OK")
