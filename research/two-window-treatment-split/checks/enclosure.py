"""Rerun the referee's interval program for the critical-point examples, then try to break it.

../audit-opus-2/edge_enclosure.cpp bounds the objective from above at one interior point and from below on the
three edges of the feasible triangle. Every operation is rounded outward. This script
  1. compiles it, reruns the five certified cases and compares the bounds with those stated on this page;
  2. runs it on eight altered problems, which it must refuse to certify;
  3. alters the program itself in eight places, and checks that the tests of step 1 notice.
Needs a C++17 compiler (variable CXX, default g++) and the Python standard library.
"""
import os
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
SOURCE = (HERE.parent/'audit-opus-2'/'edge_enclosure.cpp').read_text()

# Rates in units of 1e-5: r1 r2 gamma1 gamma2 alpha1 alpha2 beta1 beta2. Then start (numerator denominator numerator),
# T, point in units of 1e-3, weights, and the bound to reach on the boundary in units of 1e-7.
MAIN = '4000 34000 10 1000 300 50000 30000 50 100 101 1 31 1050 1410 1 1 8350000'.split()
SIDE = '4000 34000 100 10000 300 5000 11000 30 100 101 1 2'.split()
CASES = [   # name, arguments, stated upper bound at the point, stated lower bound on the boundary, scale of the weights
    ('weights (1,1), T=31', MAIN, .8228776, .8350, 1),
    ('weights (0,1), T=2', SIDE+'500 1154 0 1 96700'.split(), .0095861, .0096790, 1),
    ('weights (0,1), T=31, ratio 3 for both types',
     '15000 34000 40 1200 30000 99000 10000 33000 30 31 1 31 1274 1417 0 1 217500'.split(), .0216200, .0217500, 1),
    ('weights (0.0001,1), T=2', SIDE+'500 1154 1 10000 967000000'.split(), .0096696, .0097321, 10000),
    ('weights (0.0002,1), T=2', SIDE+'538 1363 2 10000 975000000'.split(), .0097484, .0097849, 10000),
]


def build(source, folder, name):
    path = folder/(name+'.cpp')
    path.write_text(source)
    exe = folder/name
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++17', '-O2', '-ffp-contract=off', '-o', str(exe), str(path)],
                   check=True)
    return exe


def certify(exe, args):
    """Return (upper bound at the point, lower bound on the boundary), or None if nothing is certified."""
    r = subprocess.run([str(exe), *args], capture_output=True, text=True, timeout=300)
    m = re.search(r'CERTIFIED: e\(interior point\) <= (\S+) < (\S+) <= e on the boundary: yes', r.stdout)
    if r.returncode or not m:
        return None
    return float(m[1]), float(m[2])


def good(exe, cases=CASES):
    for name, args, top, bottom, scale in cases:
        got = certify(exe, args)
        # not only a gap: the value at the point must also agree with the stated one to its last digit
        if not got or not top-2e-7 < got[0]/scale <= top or got[1]/scale < bottom:
            return False
    return True


def changed(**kw):
    names = 'r1 r2 g1 g2 a1 a2 b1 b2 n1 d n2 T D1 D2 p1 p2 bound'.split()
    args = list(MAIN)
    for k, v in kw.items():
        args[names.index(k)] = str(v)
    return args


BAD_PROBLEMS = {
    'boundary bound above the true minimum': changed(bound=8420000),
    'point on the boundary': changed(D1=0, D2=1684),
    'point (0.1, 0.1)': changed(D1=100, D2=100),
    'point (3, 0)': changed(D1=3000, D2=0),
    'weights (1, 0)': changed(p2=0),
    'both ratios alpha/beta equal to 3': changed(b1=100, b2=16667),
    'the two values of beta exchanged': changed(b1=50, b2=30000),
    'no regrowth time, T = 2': changed(T=2),
}
BAD_PROGRAMS = [
    ('I n1=(k==0?I(1):I(0))-a[k]-b[k]', 'I n1=(k==0?I(1.01):I(0))-a[k]-b[k]'),
    ('fx=q.r1*n1+q.g2*R[k]', 'fx=q.r1*n1+q.g1*R[k]'),
    ('fy=fy-q.g2;', 'fy=fy-q.g1;'),
    ('fx=fx-two*q.b1*S.D*S.D', 'fx=fx-q.b1*S.D*S.D'),
    ('gg.sc=rat(49,50);for(int i=0;i<16;i++)if(!both(I(0),1.0/16,gg,gg))return false;}\n  for(int i=0;i<nw',
     'gg.sc=rat(1,2);for(int i=0;i<16;i++)if(!both(I(0),1.0/16,gg,gg))return false;}\n  for(int i=0;i<nw'),
    ('i<(int)(16*(q.T-2))', 'i<(int)(8*(q.T-2))'),
    ('hx=hx-S.dD*(q.a1+four', 'hx=hx-I(9)*S.dD*(q.a1+four'),
    ('c[k+1].y=divp(fy,k+1)', 'c[k+1].y=divp(fy,k+2)'),
]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        exe = build(SOURCE, tmp, 'enclosure')
        for case in CASES:
            got = certify(exe, case[1])
            if not good(exe, [case]):
                sys.exit(f'FAILED: {case[0]}: {got}')
            print(f'{case[0]}: at most {got[0]/case[4]:.10f} at the point, above {got[1]/case[4]:.10f} on the boundary')
        for name, args in BAD_PROBLEMS.items():
            if certify(exe, args):
                sys.exit('NOT REJECTED: '+name)
            print('rejected problem:', name)
        for k, (old, new) in enumerate(BAD_PROGRAMS):
            if SOURCE.count(old) != 1:
                sys.exit('pattern not unique: '+old)
            if good(build(SOURCE.replace(old, new), tmp, f'bad{k}')):
                sys.exit('NOT NOTICED: '+new)
            print('noticed altered program:', new.split('\n')[0][:60])
    print(f'enclosure.py: {len(CASES)} cases certified, {len(BAD_PROBLEMS)} altered problems and '
          f'{len(BAD_PROGRAMS)} altered programs rejected')


if __name__ == '__main__':
    main()
