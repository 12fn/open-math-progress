#!/usr/bin/env python3
"""Corrupts certificates and confirms check_certificates.check rejects each corruption. Stdlib only."""
import copy, json, os, sys
from fractions import Fraction as F
from check_certificates import check, psd
here = os.path.dirname(os.path.abspath(__file__))
cs = [c for i in (1, 2) for c in json.load(open(os.path.join(here, f'certificates-{i}.json')))]
base = [cs[i] for i in (0, 37, 90, 133, 200)]
total = missed = 0
def expect_reject(name, c, want=None):
    global total, missed
    total += 1
    ok, why, _ = check(c)
    if ok or (want and want not in str(why)):
        missed += 1; print('NOT REJECTED AS EXPECTED:', name, why)
def scaled(c, part, key, fac):
    d = copy.deepcopy(c); d[part][key] = str(F(d[part][key])*fac); return d
for c in base:
    assert check(c)[0]
    for key in c['V']: expect_reject('V '+key, scaled(c, 'V', key, F(1001, 1000)))
    for key in c['moments']: expect_reject('moment '+key, scaled(c, 'moments', key, F(1001, 1000)))
    for part in ('V', 'moments'):
        for key in c[part]:
            d = copy.deepcopy(c); del d[part][key]; expect_reject(f'drop {part} {key}', d)
    d = copy.deepcopy(c); d['U'] = str(1+(F(c['U'])-1)*(1-F(1, 10**9))); expect_reject('U too small', d, 'S not SOS')
    d = copy.deepcopy(c); d['U'] = str(F(c['U'])+F(1, 1000)); expect_reject('U too big', d, 'gap')
    d = copy.deepcopy(c); d['R'] = str(F(c['R'])*F(1001, 1000)); expect_reject('R changed', d)
    d = copy.deepcopy(c); d['sigma'] = str(F(c['sigma'])*2); expect_reject('sigma changed', d)
    d = copy.deepcopy(c); d['sigma'] = str(-F(c['sigma'])); expect_reject('sigma negative', d, 'parameters')
    d = copy.deepcopy(c); d['k'] = '1'; expect_reject('k below threshold', d, 'parameters')
    d = copy.deepcopy(c); d['V']['p11*t11'] = '1/1000000'; expect_reject('extra V term', d, 'cubic')
assert psd([[F(1), F(1)], [F(1), F(1)]]) and not psd([[F(0), F(1)], [F(1), F(1)]]) and not psd([[F(1), F(2)], [F(2), F(1)]])
print(f"{total} corrupted certificates, {total-missed} rejected, {missed} missed")
sys.exit(1 if missed else 0)
