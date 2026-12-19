#!/usr/bin/env python3
"""Scan every JSON file read by the inherited loader (and grind3's plain JSON)
for non-integer numeric tokens (floats, NaN, Infinity). The inherited loader
uses json.load, which would silently accept them."""
import glob, json, os
UP = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
pats = ['certs_allv/h*_t*.json', 'allv2/tt/h*_t*.json', 'allv2/xc/x_m*_c*.json', 'allv2/zc/z_m*_l*_c*.json',
        'allv2/sc/*.json', 'certs/shave_*.json', 'certs/direct_h*.json', 'certs_state/*.json', 'mixc/mix_h*.json',
        'grind3/*.json']
def bad(tok): raise ValueError('non-integer token %r' % tok)
n = 0
for p in pats:
    for f in sorted(glob.glob(os.path.join(UP, p))):
        with open(f) as fh:
            json.load(fh, parse_float=bad, parse_constant=bad)
        n += 1
print('scanned', n, 'JSON files: no float/NaN/Infinity tokens')
