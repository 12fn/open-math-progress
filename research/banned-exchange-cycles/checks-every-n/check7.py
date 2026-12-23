"""Conjecture 1 for n = 7. Take an arc whose shortest legal cycle is as long as possible, of length L. For L <= 3 use Theorem 4 of
../proof.md. For L = 4..7 name the arc 0->1 and the cycle 0,1,..,L-1. make7.py checks the clauses from the definitions, n7.cpp relabels
them in all 5040 ways and adds "every arc is usable", "not one of the 8 exceptions" and the case L. CaDiCaL refutes each case,
and n7.cpp replays its LRAT proof. The solver is not trusted. Needs g++, about 2 GB of memory and 1 GB of temporary disk space, and 3 minutes.
Usage: python3 check7.py path/to/cadical [temporary directory]"""
import sys, os, subprocess, tempfile
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
H = os.path.dirname(os.path.abspath(__file__)); cad = sys.argv[1]
ok = True
with tempfile.TemporaryDirectory(dir=sys.argv[2] if len(sys.argv) > 2 else None) as d:
    x = os.path.join(d, 'n7'); f = os.path.join(d, 'f.cnf'); p = os.path.join(d, 'p.lrat'); c = os.path.join(d, 'clauses7.txt')
    subprocess.run([sys.executable, os.path.join(H, 'make7.py'), c], check=True)
    subprocess.run(['g++', '-O2', '-o', x, os.path.join(H, 'n7.cpp')], check=True)
    for L in (7, 6, 5, 4):
        subprocess.run([x, 'build', c, str(L), f], check=True)
        r = subprocess.run([cad, '-q', '--lrat=1', '--no-binary', f, p], capture_output=True).returncode
        ok = r == 20 and subprocess.run([x, 'check', c, str(L), p]).returncode == 0 and ok
print('n = 7:', 'VERIFIED' if ok else 'NOT VERIFIED'); sys.exit(not ok)
