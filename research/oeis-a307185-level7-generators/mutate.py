"""Exercise the standalone validator on damaged copies in memory."""
from copy import deepcopy
import check


def mutations(good):
    bad = deepcopy(good)
    bad[-1]['total'] += 1
    yield 'wrong level-7 total', bad

    bad = deepcopy(good)
    bad[-1]['sinks'][4] -= 1
    bad[-1]['sinks'][3] += 1
    yield 'sink columns changed, same total', bad

    bad = deepcopy(good)
    del bad[-1]['fixed']['7']
    yield 'missing zero class', bad

    bad = deepcopy(good)
    # Identity class size 1, transposition class size C(7,2)=21.
    # Preserve every column of the Burnside sum.
    bad[-1]['fixed']['1,1,1,1,1,2'][0] += 1
    bad[-1]['fixed']['1,1,1,1,1,1,1'][0] -= 21
    yield 'wrong fixed counts preserving all orbit counts', bad

    bad = deepcopy(good)
    bad[0]['total'] = True
    yield 'noninteger count', bad

    yield 'truncated certificate', good[:-1]


if __name__ == '__main__':
    expected = check.recompute()
    original = check.read('certificates/counts.json')
    check.validate(original, expected)
    print('ACCEPT original')
    for case, changed in mutations(original):
        try:
            check.validate(changed, expected)
        except ValueError:
            print('REJECT', case)
        else:
            raise SystemExit('checker accepted ' + case)
