"""Altered statements and altered certificates. Each entry changes one line of a check program (in a temporary folder) and runs it.
The changed program must stop with a failed assertion (a C++ program: with exit code 1 and a line that says FAILED).
If it still passes, or stops for any other reason, this program fails. Set CXX to choose the C++ compiler.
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
 ("statement P: no correction for the lag of the ants","check_series.cpp",["4","1"],"#define LAG 1","#define LAG 0"),
 ("model for P: ants walking back leave only 90 percent of the scent","check_series.cpp",["4","1"],"p[e]=dl*(p[e]+y+z)/A;","p[e]=dl*(p[e]+y+.9*z)/A;"),
 ("statement P1: lag bound 0.9 M instead of 2 M","check_smallest.py",[],"LAG=2;","LAG=.9;"),
 ("statement Q: the backward bunch starts one vertex further on","check_long_cycle.py",[],"F['v']=B['v']=mpf(1)","F['v']=B['x1']=mpf(1)"),
 ("statement Q: 2 percent of the ants extra lost at one vertex of the cycle","check_long_cycle.py",[],"sv['w1']=sv['w2']=sqrt(K0)","sv['w1']=sv['w2']=sqrt(K0);sv['x1']*=mpf('.98')"),
 ("statement L': scent 1e3 instead of 1e40 on the edge pair is enough","cert_lossy_empty.py",[],"I(10)**k,2500)\n    assert r and","I(10)**3,2500)\n    assert r and"),
 ("statement N': the growth A-1 may be 100 times larger","cert_mult_empty.py",[],"1+I(1)/I(10)**l","1+I(100)/I(10)**l"),
 ("identity (R.2): the two weights swapped","check_ties.py",["30"],"**2/c[j]+(x[j]-avout(lambda q:x[q],E[j][0]))**2/(1-c[j])","**2/(1-c[j])+(x[j]-avout(lambda q:x[q],E[j][0]))**2/c[j]"),
 ("identity (T.2): the term (1-delta)^2 dropped","check_periodic.py",[],"Y=2*B*(1-e+e*e)+2-e","Y=2*B*(1-e)+2-e"),
]
only=[int(sys.argv[1])] if len(sys.argv)>1 else range(1,len(CASES)+1)
with tempfile.TemporaryDirectory() as T:
    for n in only:
        what,prog,args,old,new=CASES[n-1]; s=open(os.path.join(here,prog)).read(); assert s.count(old)==1,("text to alter not found exactly once",prog,old)
        f=os.path.join(T,prog); open(f,"w").write(s.replace(old,new))
        if prog.endswith(".cpp"):
            x=f[:-4]; subprocess.run([os.environ.get("CXX","g++"),"-std=c++17","-O2","-o",x,f],check=True)
            r=subprocess.run([x]+args,capture_output=True,text=True); assert r.returncode==1 and "FAILED" in r.stdout,("NOT NOTICED",what,r.returncode,r.stdout[-300:])
            print("rejected %2d: %s"%(n,what),flush=True); continue
        r=subprocess.run([sys.executable,f]+args,capture_output=True,text=True); last=(r.stderr.strip().split("\n") or [""])[-1]
        assert r.returncode!=0 and last.startswith("AssertionError"),("NOT NOTICED",what,r.returncode,r.stdout[-300:],last)
        print("rejected %2d: %s"%(n,what),flush=True)
print("%d altered statements or certificates, all rejected"%len(list(only))); print("ALL OK")
