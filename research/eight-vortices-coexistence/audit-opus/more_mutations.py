"""Extra mutations (referee). Runs copies of check.py/cert.json in a scratch directory given as argv[1]."""
import json,subprocess,sys,pathlib
src=pathlib.Path(__file__).resolve().parent.parent; W=pathlib.Path(sys.argv[1])
code=(src/'check.py').read_text(); cert=json.loads((src/'cert.json').read_text())
def run(name,c=code,d=cert,expect_fail=True):
    (W/'c.py').write_text(c); (W/'d.json').write_text(json.dumps(d))
    r=subprocess.run([sys.executable,'-I','-S','c.py','d.json'],cwd=W,capture_output=True,text=True)
    last=(r.stderr.strip().splitlines() or ['PASS'])[-1][:110]; where=[l.strip() for l in r.stderr.splitlines() if ', in ' in l][-1:] 
    print(('ok  ' if (r.returncode!=0)==expect_fail else 'BAD '),name,'->',last,where); sys.stdout.flush()
def rep(a,b,cnt=1):
    assert code.count(a)>=1,a; return code.replace(a,b,cnt)
import copy
def D(f): d=copy.deepcopy(cert); f(d); return d
run('baseline',expect_fail=False)
# physics mutations: the certificate must stop solving the wrong equations
run('force 7->6',rep('q * (7 + 4 * w * q)','q * (6 + 4 * w * q)'))
run('speed convention 4w->2w (the factor of two)',rep('q * (7 + 4 * w * q)','q * (7 + 2 * w * q)'))
run('momentum weights',rep('(4 if i != 2 else 8) * q','(4 if i != 2 else 7) * q'))
run('algebra L doubled',rep('t * T([S // 100])','t * T([S // 50])'))
# certificate mutations
run('swap two adjacent A patches',d=D(lambda d:d[0].__setitem__(slice(10,12),d[0][10:12][::-1])))
run('drop last S patch',d=D(lambda d:d[1].pop()))
run('duplicate patch',d=D(lambda d:d[0].__setitem__(100,d[0][99])))
run('float entry',d=D(lambda d:d[0][5][0].__setitem__(0,float(d[0][5][0][0]))))
run('reflected odd sign b,c,e only',d=D(lambda d:[d[0][i].__setitem__(k,[-v for v in d[0][i][k]]) for i in range(145) for k in (4,)]))
def small(d): d[0][68][8][0]+=10**9
run('harmless 1e-13 predictor shift (must still pass)',d=D(small),expect_fail=False)
# conclusion mutations: enclosures shifted by one unit must fail
for a,b in [('"3.12520429", "3.12520430"','"3.12520430", "3.12520431"'),('"3.05135154", "3.05135155"','"3.05135153", "3.05135154"'),
 ('"1.91901170", "1.91901171"','"1.91901171", "1.91901172"'),('"1.93646712", "1.93646713"','"1.93646711", "1.93646712"'),
 ('"0.66", "0.68"','"0.67", "0.68"'),('"1.87814811", "1.87814812"','"1.87814812", "1.87814813"'),('"3.13318", "3.13319"','"3.13319", "3.13320"')]:
    run('shift '+a,rep(a,b))
run('crossing sign lower',rep('"3.0735530", "2.20492483536"','"3.0735535", "2.20492483536"'))
run('claim Hessian of -H',rep('assert a.low() > 0, (k','assert (-a).low() > 0, (k'))
run('fix nothing: d direction not removed on unstable arm (delta d allowed via e0 only)',rep('col(i) + (col(1) if i == 3 else zero) + (col(0) - col(2)) * u[i]','col(i) + (col(1) if i == 3 else zero) + (col(0)) * u[i]'))
