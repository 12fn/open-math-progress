"""Planted errors: check.py must fail when one of its bounds is made too small, or when its data are changed. The copies are made in a
temporary folder. usage: python3 plants.py     (about one minute; only the parts 0, 1, 2 and 4 and the uniform estimates are run)"""
import json, os, subprocess, sys, tempfile
H=os.path.dirname(os.path.abspath(__file__)); SRC=open(H+'/check.py').read(); CT=open(H+'/certificate.json').read(); CO=open(H+'/constants.json').read(); TH=open(H+'/thresholds.txt').read()
CUT="def multis():\n        yield ()\n"      # leave out the finite list, which takes the time
assert SRC.count(CUT)==1; SRC=SRC.replace(CUT,CUT+"        return\n").replace("need(used==set(RS)","need(True")
def sub(a,b):
    assert SRC.count(a)==1,(SRC.count(a),a); return SRC.replace(a,b),CT,CO
def con(i,f):
    c=json.loads(CO)
    for r in c['C']: r[i]*=f
    return SRC,CT,json.dumps(c)
def cert(f): c=json.loads(CT); f(c); return SRC,json.dumps(c),CO
def moved(c):
    n=0
    for r in c['pairs']:
        k=r[2]
        if n<40 and len(k)==2 and len(k[0][0])==len(k[1][0]) and min(k[0][1],k[1][1])>300000: k[0][1]-=200000; k[1][1]+=200000; n+=1
T=[('nothing changed',(SRC,CT,CO)),
 ('all penalties of the rules halved',sub('return (xp,.5*max(d2.max(),0)+SL),(xm,.5*max(-d2.min(),0)+SL)','return (xp/2,.25*max(d2.max(),0)+SL),(xm/2,.25*max(-d2.min(),0)+SL)')),
 ('penalties of the uniform estimates halved',sub('def pm(TB,nm,g,k): return min(','def pm(TB,nm,g,k): return .5*min(')),
 ('uniform estimates: sign error of an earlier version for D_Y',sub("pm(TB,'Y*',dy,k)","max(pm(TB,'Y+',dy,k),pm(TB,'Y-',dy,k))")),
 ('uniform estimates: loss at the parent left out',sub('-t3-t4-t5-EPS','-t3-t5-EPS')),
 ('uniform estimates: loss at the root left out',sub('dele.f-t1-t2-','dele.f-t1-')),
 ('uniform estimates: loss of the other arms left out',sub('-t2-t3-t4-','-t2-t4-')),
 ('uniform estimates: loss of the other arms halved',sub('    t3=float(','    t3=.5*float(')),
 ('table of the penalties 5 % too small',sub('return tab,S0*cfun(i,SMIN)*SMIN**3','return .95*tab,S0*cfun(i,SMIN)*SMIN**3')),
 ('table in the first cell halved',sub('return tab,S0*cfun(i,SMIN)*SMIN**3','return tab,.5*S0*cfun(i,SMIN)*SMIN**3')),
 ('Psi 5 % too small',sub('return s*(1+RES)','return s*.95')),
 ('long threads: error halved',sub('    return t\ndef tail','    return t/2\ndef tail')),
 ('sign of I_B in the integrand of min(tau1,tau2)',sub('cz=cz+c.IB*z','cz=cz-c.IB*z')),
 ('sign of I_B in I_A',sub('dA=dA-x*c.IA+z*c.IB','dA=dA-x*c.IA-z*c.IB')),
 ('constant c+_3 lowered by 1 %',con(1,.99)),
 ('one unit of 2^-20 added to a weight',cert(lambda c:c['pairs'][77][2][0].__setitem__(1,c['pairs'][77][2][0][1]+1))),
 ('weight 0.19 moved in 40 pair rules',cert(moved)),
 ('one pair rule removed',cert(lambda c:c['pairs'].pop(4000))),
]
bad=0
with tempfile.TemporaryDirectory() as D:
    for i,(nm,(s,c,k)) in enumerate(T):
        for f,x in (('check.py',s),('certificate.json',c),('constants.json',k),('thresholds.txt',TH)):
            with open(D+'/'+f,'w') as g: g.write(x)
        r=subprocess.run([sys.executable,'-I','-B',D+'/check.py','short'],capture_output=True,text=True); l=[x.split('FAILED: ')[1] for x in (r.stdout+r.stderr).splitlines() if 'FAILED' in x]; ok=(r.returncode!=0)==(i>0); bad+=not ok
        print('ok  ' if ok else 'BAD ',nm,'->','accepted' if r.returncode==0 else 'refused: '+(l[0][:90] if l else 'stopped'),flush=True)
print('ALL PLANTED ERRORS FOUND' if not bad else 'NOT FOUND: %d'%bad); sys.exit(bool(bad))
