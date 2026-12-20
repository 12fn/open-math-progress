#!/usr/bin/env python3
"""Offline check of search output, submitted witnesses, predictions and bounds.
Run python3 check.py [path/to/arXiv.pdf]. No project code is imported.
"""
import ast
import csv
import hashlib
import itertools
import math
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

if not __debug__:
    raise SystemExit('Run without -O to keep the assertions enabled')
HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'data'


def bare(n):
    return (n + 4) // 2


def prediction(n):
    assert n >= 4
    return bare(n) - int(n in (6, 10))


def slack(n, k):
    g = n - k
    return 3*n*n - g*g - 6*(n+1)*g - 2


def lower(n):
    # Direct integer test, also compare the quadratic formula.
    k = next(k for k in range(n+1) if slack(n, k) >= 0)
    assert k == 4*n+3-math.isqrt(12*n*n + 18*n + 7)
    return k


def zero_slack(n, k):
    # Referee's additional test, see AUDIT.md. Both sides scaled by 12.
    g, q = n-k, 2*k-n
    assert q >= 1
    return 2*g*slack(n, k) - 3*(g*(g+1) - q*(q-1))


def verify(n, k, labels, required):
    assert len(labels) == n, (n, labels)
    assert all(type(x) is int and -1 <= x < n for x in labels)
    chosen = [(v, r) for v, r in enumerate(labels) if r != -1]
    assert len(chosen) == len({r for _, r in chosen}) == k, (n, k, chosen)
    if required:
        assert labels.count(0) == 1
    for w in range(n):
        assert any(abs(w-v) == r for v, r in chosen), (n, w, chosen)
    assert k >= lower(n)
    if 0 in labels:
        assert zero_slack(n, k) >= 0, (n, k)


def literal(n, required):
    # Unrestricted enumeration of injections, no pair decomposition.
    hits = [[sum(1 << w for w in range(n) if abs(v-w) == r)
             for r in range(n)] for v in range(n)]
    for k in range(1, n+1):
        for vertices in itertools.combinations(range(n), k):
            for radii in itertools.permutations(range(n), k):
                if required and 0 not in radii:
                    continue
                seen = 0
                for v, r in zip(vertices, radii):
                    seen |= hits[v][r]
                if seen == (1 << n)-1:
                    return k
    return None


def check27():
    # k <= 15 requires at least 12 double assignments. Test just this
    # necessary condition, even ignoring all constraints on singleton hits.
    def fits(radii, used, served):
        if not radii:
            return True
        r = radii[0]
        for c in range(r, 27-r):
            if c not in used and c-r not in served and c+r not in served:
                if fits(radii[1:], used | {c}, served | {c-r, c+r}):
                    return True
        return False
    assert not any(fits(rs, set(), set()) for rs in
                   itertools.combinations(range(13, 0, -1), 12))
    print('P27: no packing for any of the 13 choices of 12 double radii')


def read_rows(file):
    for row in (HERE / file).read_text().splitlines():
        n, rule, k, p, s, result, *w = row.split()
        assert rule in ('required', 'optional')
        assert int(p) >= 1 and int(s) >= 0 and result in ('YES', 'NO')
        n, k = int(n), int(k)
        if result == 'YES':
            verify(n, k, list(map(int, w)), rule == 'required')
        else:
            assert not w
        yield n, rule == 'required', k, result == 'YES'


def check_search():
    found = {}
    rows = iter(read_rows('search.tsv'))
    for n in range(1, 59):
        for req in (True, False):
            found[n, req] = None
            for k in range(n-(n-1)//2, n+1):
                v, r, c, ok = next(rows)
                assert (v, r, c) == (n, req, k)
                if ok:
                    found[n, req] = k
                    break
            if n <= 9:
                assert found[n, req] == literal(n, req)
    assert next(rows, None) is None
    assert {n for n, r in found if found[n, r] is None} == {2, 3}
    assert found[1, True] == found[1, False] == 1
    print('Search log complete for 1..58, both modes. Raw injections agree for 1..9.')
    check27()
    for req in (True, False):
        ns = [n for n in range(4, 59) if found[n, req] != prediction(n)]
        print('Required' if req else 'Optional', 'mismatches vs Conj. 6.2 through 58:', ns)
        assert all(found[n, req] > prediction(n) for n in range(4, 59)
                   if n >= 45 or (n >= 31 and n%2))
    print('Zero convention changes the optimum at',
          [n for n in range(1, 59) if found[n, True] != found[n, False]])
    assert found[27, True] == found[27, False] == 16
    assert [n for n in range(4, 59) if found[n, True] == prediction(n)] == (
        list(range(4, 27)) + list(range(28, 39, 2)))
    assert {n for n in range(17, 55) if found[n, True] != lower(n)} == {27,29,40,42,44}
    return found


def read_list(line):
    tokens = ast.literal_eval(line[line.index('['):])
    return [-1 if t == '_' else t for t in tokens]


def check_data(found):
    gammas, ilps, pairs, timeouts = {}, [], defaultdict(list), []
    wrong_conj = []
    for path in sorted(DATA.glob('gamma_*.out')):
        for i, row in enumerate(path.read_text().splitlines(), 1):
            if 'no verdict' in row:
                print('Excluded', path.name, i, row)
                continue
            m = re.fullmatch(r'n=(\d+) mode=([az]) gamma=(\d+) conj=(\d+) \| \[(.*)\]', row)
            assert m, row
            n, req, k = int(m[1]), m[2] == 'z', int(m[3])
            if int(m[4]) != prediction(n):
                wrong_conj.append((path.name, i, n))
            labels = [-1 if x == '_' else int(x) for x in m[5].split(', ')]
            verify(n, k, labels, req)
            assert (n, req) not in gammas and found[n, req] == k
            gammas[n, req] = k
    assert set(gammas) == set(itertools.product(range(4, 53), (True, False)))
    print(len(gammas), 'gamma witnesses passed and agree with independent minima.')
    print('Wrong conj fields (file, line, n):', wrong_conj)
    for path in sorted(DATA.glob('ilp*.out')):
        for row in path.read_text().splitlines():
            m = re.match(r'ilp n=(\d+) mode=([az]): optimal=True value=(\d+) bound=(\d+) verified=True', row)
            assert m, row
            n, req, k = int(m[1]), m[2] == 'z', int(m[3])
            verify(n, k, read_list(row), req)
            assert k == int(m[4]) == found[n, req]
            ilps.append((n, m[2]))
    print('ILP records checked:', ilps)
    for path in sorted(DATA.glob('pairs*.out')):
        for row in path.read_text().splitlines():
            m = re.match(r'n=(\d+) k=(\d+) LB=(\d+) ', row)
            assert m, row
            n, k, lb = map(int, m.groups())
            assert lb == lower(n)
            if 'UNKNOWN' in row:
                timeouts.append((n, k))
                continue
            assert 'zero=1 FOUND' in row and k in (lb, lb+1)
            verify(n, k, read_list(row), True)
            pairs[n].append(k)
    print('Pairs:', sum(map(len, pairs.values())), 'valid witnesses,',
          len(pairs), 'distinct orders. UNKNOWN:', timeouts)
    print('Stored pairs hitting LB:', sorted(n for n in pairs if min(pairs[n]) == lower(n)))
    assert set(range(55, 120)) - set(pairs) == {109, 113, 118}
    for row in (DATA/'lp.out').read_text().splitlines():
        m = re.match(r'n=(\d+) status=0 LP=([0-9.]+).*moment g=(\d+)', row)
        assert m, row
        n, val = int(m[1]), float(m[2])
        assert math.floor(val) == n - lower(n) == int(m[3])
        if n == 100:
            assert abs(val - (math.sqrt(12*n*n+18*n+7)-3*n-3)) < 0.002
    print('LP numerical comparisons checked from printed objective values only.')
    return pairs


def check_pdf(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == (
        '942857e8faf60901acb24b58a0b843c49d78e71702b2a09433f64f7aadcd9a34')
    pages = subprocess.check_output(['pdftotext', '-layout', str(path), '-'],
                                    encoding='utf8').split('\f')
    assert 'Definition 1.1.' in pages[1] and 'Conjecture 6.2.' in pages[16]
    bad = {}
    for num, row in re.findall(r'P(\d+)\s*:\s*\[([^\]]*)\]', pages[15]):
        n = int(num)
        labels = [-1 if x.strip() == '□' else int(x) for x in row.split(',')]
        if len(labels) != n:
            bad[n] = len(labels)
        else:
            verify(n, prediction(n), labels, True)
    assert bad == {23:22, 24:23, 25:24}
    print('arXiv v1 p.16 short path lists (n -> actual length):', bad)


def check_thresholds():
    for d, threshold in [(3, 31), (4, 45), (6, 73), (8, 101), (10, 129)]:
        def poly(n):
            return n*n + (12-14*d)*n + d*d-12*d+8
        # Consecutive differences are positive here and increasing.
        assert poly(threshold+1) > poly(threshold) > 0
        assert poly(threshold-1) <= 0
        print('d =', d, 'threshold =', threshold, 'polynomial =', poly(threshold))


def compare(found, pairs):
    larger = {}
    for n, req, k, ok in read_rows('large.tsv'):
        assert req and ok and n not in larger
        assert lower(n) <= k <= lower(n)+1
        larger[n] = k
    assert sorted(larger) == list(range(59, 121))
    # Reported equality orders include cases with no stored LB witness.
    for n in [56, 58, 59, 61, 63, 65, 67, 69, 74, 76, 78]:
        assert (found[n, True] if n <= 58 else larger[n]) == lower(n)
    uncertain = []
    extra = []
    with (HERE/'values.csv').open('w', newline='') as f:
        out = csv.writer(f, lineterminator='\n')
        out.writerow(['n','ceil((n+3)/2)','Conj_6.2','LB','mandatory_zero_lower_bound',
                      'zero_required','zero_optional','best_submitted_zero_witness'])
        for n in range(1,121):
            lb = lower(n)
            lb0 = lb + (zero_slack(n, lb) < 0)
            if lb0 != lb:
                extra.append(n)
            if n <= 58:
                a, b = found[n, True], found[n, False]
                if a is None:
                    assert b is None
                    a = b = 'none'
                else:
                    assert lb0 <= a <= lb+1 and lb <= b <= a
            else:
                k = larger[n]
                assert lb0 <= k
                a = k if k == lb0 else f'{lb0}..{k}'
                b = k if k == lb else f'{lb}..{k}'
                if k != lb0:
                    uncertain.append(n)
            best = min(pairs[n]) if n in pairs else (found[n, True] if 4 <= n <= 52 else '')
            out.writerow([n, bare(n), prediction(n) if n >= 4 else '', lb, lb0, a, b, best])
    print('Verified', len(larger), 'new mandatory-zero witnesses on 59..120.')
    print('Mandatory-zero inequality excludes LB at', extra)
    print('Remaining two-value intervals for mandatory zero:', uncertain)


if __name__ == '__main__':
    check_thresholds()
    found = check_search()
    pairs = check_data(found)
    if len(sys.argv) == 2:
        check_pdf(Path(sys.argv[1]))
    compare(found, pairs)
    print('All checks passed.')
