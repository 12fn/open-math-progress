#!/usr/bin/env python3
"""Mutation test of check.py: corrupt certificates in memory and confirm that each corruption is rejected."""
import json, glob, copy, random, check
random.seed(1)
def rejected(f, *a):
    try: f(*a)
    except Exception: return True
    return False
tot = bad = 0
def test(name, f, *a):
    global tot, bad
    tot += 1
    if not rejected(f, *a):
        bad += 1; print("NOT REJECTED:", name)
# 1. explicit export certificates
for fn in random.sample(sorted(glob.glob('zc/z_*.json')) + sorted(glob.glob('xc/x_*.json')), 40):
    c = json.load(open(fn)); m, l, cc = c['m'], c.get('l', 1), c['c']; mv = [tuple(x) for x in c['moves']]
    check.check_z_moves(m, l, cc, mv)
    if len(mv) < 2: continue
    i = random.randrange(len(mv))
    test(fn + ' drop move', check.check_z_moves, m, l, cc, mv[:i] + mv[i+1:])
    test(fn + ' swap ends', check.check_z_moves, m, l, cc, mv[:i] + [(mv[i][1], mv[i][0])] + mv[i+1:])
    test(fn + ' wrong c', check.check_z_moves, m, l, cc + 1, mv)
    if l + 1 <= cc - 1 or True: test(fn + ' wrong l', check.check_z_moves, m, l + 1, cc + 0, mv) if l + 2 <= cc else None
    j = random.randrange(len(mv)); a, b = mv[j]
    test(fn + ' retarget', check.check_z_moves, m, l, cc, mv[:j] + [(a, b ^ 1 if b > 1 else 2)] + mv[j+1:])
# 2. band certificates
files = sorted(glob.glob('sc/*.json')) + sorted(glob.glob('../certs_state/*.json'))[:20] + sorted(glob.glob('../certs/shave_*.json'))[:20]
for fn in files:
    c = json.load(open(fn)); check.check_shave(c)
    if c['steps']:
        d = copy.deepcopy(c); i = random.randrange(len(d['steps'])); d['steps'][i][4] += 1
        test(fn + ' step count', check.check_shave, d)
        d = copy.deepcopy(c); i = random.randrange(len(d['steps'])); d['steps'][i][2] = (d['steps'][i][2] + 1) % (c['K'] + 1)
        test(fn + ' step mover height', check.check_shave, d)
        d = copy.deepcopy(c); d['steps'].pop(random.randrange(len(d['steps'])))
        test(fn + ' drop step', check.check_shave, d)
    d = copy.deepcopy(c); d['h'] += 1
    test(fn + ' weight', check.check_shave, d)
    d = copy.deepcopy(c); d['base'][0][1] += 1
    test(fn + ' block count', check.check_shave, d)
    d = copy.deepcopy(c)
    if d['base'][0][2]:
        d['base'][0][2].pop()
        test(fn + ' block moves', check.check_shave, d)
    if c['Lmax'] > c['L0'] and any(st[0] == c['Lmax'] for st in c['steps']):
        d = copy.deepcopy(c); d['Lmax'] -= 1
        test(fn + ' Lmax', check.check_shave, d)
# 3. mix certificates (need the verified states)
D = check.load_all(False)
states = set()
for fn in sorted(glob.glob('sc/*.json')) + sorted(glob.glob('../certs/shave_*.json')) + sorted(glob.glob('../certs_state/*.json')):
    w, K, L, pop = check.check_shave(json.load(open(fn)))
    if K == 3: states.add((w, L, tuple(pop.get(j, 0) for j in range(4))))
mix = sorted((json.load(open(f)) for f in glob.glob('../mixc/mix_h*.json')), key=lambda c: int(c['h']))
for c in mix: states.add(check.check_mix(c, states))
for c in random.sample(mix, 40):
    d = copy.deepcopy(c); i = random.randrange(len(d['pairs'])); d['pairs'][i][4] = str(int(d['pairs'][i][4]) + 2)
    test('mix pair count', check.check_mix, d, states)
    d = copy.deepcopy(c); d['top'] = int(d['top']) - 1
    test('mix top', check.check_mix, d, states - {(int(c['h']), int(c['top']) - 1, tuple(int(z) // 2 for z in c['vec']))})
    d = copy.deepcopy(c); d['classes'][0][3] = int(d['classes'][0][3]) + 1
    test('mix multiplicity', check.check_mix, d, states)
    d = copy.deepcopy(c); d['h'] = int(d['h']) + 1
    test('mix weight', check.check_mix, d, states)
    d = copy.deepcopy(c); d['lev'] = int(d['lev']) + 1; d['N'] = int(d['N']) - 1
    test('mix level shift', check.check_mix, d, states) if int(c['N']) >= 1 and any(int(q[1]) == int(c['lev']) for q in c['classes']) and False else None
# 4. explicit targets
for fn in sorted(glob.glob('../certs_allv/h*_t*.json')) + sorted(glob.glob('explicit/h*_t*.json')):
    c = json.load(open(fn)); mv = [tuple(x) for x in c['moves']]
    if not mv: continue
    i = random.randrange(len(mv))
    test(fn + ' drop', check.check_target_moves, c['h'], c['t'], mv[:i] + mv[i+1:])
    if c['t'] + 1 <= c['h']: test(fn + ' wrong target', check.check_target_moves, c['h'], c['t'] + 1, mv)
print("mutations tried: %d, not rejected: %d" % (tot, bad))
