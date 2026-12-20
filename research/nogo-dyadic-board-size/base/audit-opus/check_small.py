import json, sys
sys.path.insert(0, '..')
from nogo import Board, value
import cgt
from fractions import Fraction
# 1. scout 4x4 and the certificate boards, whole board, no decomposition
for name in ['small', 'chain']:
    d = json.load(open(f'../cert/{name}.json'))
    b = Board(d['board'])
    assert b.legal_position({})
    g, n = value(b)
    print(name, len(b.vac), 'vacancies; states', n, 'value', cgt.show(g), 'claimed', Fraction(d['sixteenths'], 16), flush=True)
