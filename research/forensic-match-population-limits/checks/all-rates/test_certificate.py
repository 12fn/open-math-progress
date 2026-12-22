"""Check that independent certificate verification rejects incorrect inputs."""
import json
from pathlib import Path
from copy import deepcopy
import check


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    with open(Path(__file__).with_name('weights.json')) as f:
        good=json.load(f)
    check.verify(good,show=False)
    cases=[deepcopy(good) for _ in range(5)]
    cases[0][0][2]['0101']=1                   # fails the variance row
    cases[1][1][2]['01010202']=1              # fails the adjacent fourth moment
    cases[2][2][2]['01012323']=1              # fails the disjoint fourth moment
    cases[3][3][2]['0102']=3000001            # exceeds cap
    cases[4][0][1]='1/17'                     # uncovered interval
    for i,cert in enumerate(cases):
        try:
            check.verify(cert,show=False)
        except AssertionError:
            pass
        else:
            raise AssertionError(f'Failed to reject corruption {i}')
    print('Rejected all five damaged certificates.')

