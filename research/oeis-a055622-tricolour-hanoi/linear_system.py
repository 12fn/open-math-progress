"""The linear system of Proposition 3 (proof.md), shared by the verification scripts.

A type is written as a 3-letter string over {N,0,1,2}: floor colours of the source,
target and third peg relative to the colour of the largest disk k.
RULES[name] = (constant, [sub-types at level k-1], first k for which the rule holds).
"""
def key(s):
    return tuple(None if ch == 'N' else int(ch) for ch in s)

RULES = {
    'NNN': (1, ['1NN', '1NN'], 1),
    '1NN': (1, ['1NN', '1N2'], 1),
    '11N': (1, ['1N2', '1N2'], 1),
    '1N0': (1, ['11N', '112'], 1),
    '12N': (1, ['1N0', '1N2'], 1),
    '2N1': (1, ['12N', '120'], 1),
    '120': (1, ['110', '112'], 1),
    '110': (1, ['112', '112'], 1),
    '221': (1, ['120', '120'], 1),
    '1N2': (2, ['1N0', '2N1', '120'], 2),
    '112': (2, ['120', '120', '221'], 2),
}
ORDER = ['NNN', '1NN', '11N', '1N0', '12N', '2N1', '120', '110', '221', '1N2', '112']
