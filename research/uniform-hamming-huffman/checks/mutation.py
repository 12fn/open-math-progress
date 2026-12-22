"""Run each change in isolation, checking the specific rejection reason."""
from check import verify
from copy import deepcopy
import json
from pathlib import Path

base = json.loads(Path('certificates/7.json').read_text())
verify(base, 7)

def reject(field, index, change, reason):
    obj = deepcopy(base)
    words = obj[field]
    words[index] = change(words)
    try:
        verify(obj, 7)
    except ValueError as err:
        if str(err) == reason:
            print('rejected', field, index, reason)
            return
        raise
    raise RuntimeError('mutated certificate accepted')

reject('two', 1, lambda w: w[0], 'prefix or duplicate')
reject('three', 0, lambda w: w[1][:-1] + str(1-int(w[1][-1])), 'one-bit conflict')
reject('three', -1, lambda w: w[0]+'00', 'prefix or duplicate')
reject('three', -1, lambda w: w[-1][:-1], 'wrong profile')
reject('two', -1, lambda w: w[-1][:-1]+'2', 'not binary')
