"""Replay the certificate and check the rational implications of proof.md §§7–9."""
import argparse
from fractions import Fraction as F
import json
import subprocess
from kernel import Q, data

U = 1 << 59
COST = 10**8


def run(M, d, J, rate, delayed, rows):
    cmd = ['./grid', str(M), str(d), str(J), str(rate), str(delayed), 'trace']
    proc = subprocess.run(cmd, input=rows, text=True, capture_output=True, check=True)
    log = proc.stderr.splitlines()
    assert len(log) == J+1
    for j, line in enumerate(log):
        a, b, c, v, e, first = line.split()
        assert (a,b,c,e) == ('block',str(j),'zero_site','first')
        assert 0 <= int(v) <= 13*U and -13*M*d <= int(first) <= 13*M*d+1
    assert int(v) == int(proc.stdout)
    return [int(v), int(first)]


def verify(cert, replay=True):
    M, d, J = cert['M'], cert['d'], cert['J']
    assert 4 <= M <= 256 and M%2 == 0 and 32 <= d <= 128 and 0 <= J <= 20
    rows = data(d)
    deficit = max(Q-sum(map(int, row.split())) for row in rows.splitlines())
    assert deficit == cert['deficit']
    N = M*M*(4+3*J)//4
    assert 2*N <= 2**17  # sqrt(2*N*2^-119) <= 2^-51
    Eg = F(1,2**51) + F(13*N*deficit,Q) + F(2*N+1,U)
    print('steps', N, 'mass deficit in units of 2^-64', deficit, flush=True)
    for delayed, mode in enumerate(('ordinary','delayed')):
        rate, val, first = cert[mode]
        assert 0 < rate <= COST and 0 <= val <= 13*U
        if replay:
            print('recomputing', mode, flush=True)
            actual = run(M,d,J,rate,delayed,rows)
            assert actual == [val,first], (mode,actual)
        c = F(rate,COST)
        if not delayed:
            # If node zero has no positive value, use the first positive node.
            if val > 0:
                x = 0
                witness = F(val,U)
            else:
                assert 0 < first <= 13*M*d
                x = F(first,2**J*M*d)
                witness = F(1,U)
            assert witness > F(2*M,10**20)
            lo = c/(1+F(1,6*d*d))-x
        else:
            err = F(val,U)+Eg+c*F(1,4**J*M*M)
            z, r = F(cert['z']), F(cert['r'])
            assert z>0 and 0<r<1 and err*(1/z**2+1/r) <= c
            hi = c/(1-r)+z
    assert 0 < F(cert['lo']) < lo < hi < F(cert['hi']) < 1
    print('exact outer bounds',lo,hi)
    print('{} < c_* < {}'.format(cert['lo'],cert['hi']))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run without Python optimization')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',nargs='?',default='certificate.json')
    parser.add_argument('--bounds-only',action='store_true',
                        help='assume the recorded grid outputs, checking only the bounds')
    args = parser.parse_args()
    if args.bounds_only:
        print('Conditional on the recorded grid outputs')
    with open(args.file) as f:
        verify(json.load(f),not args.bounds_only)
