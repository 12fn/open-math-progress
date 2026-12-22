"""Damage the 20-voter certificate in several ways and require a rejection for the right reason."""
import json
from pathlib import Path

from check20 import check


def swap_row(data, row):
    data['weights'][0] = row


DAMAGE = [
    ('individual weights 84 and 126', 'changed outcome', lambda d: swap_row(d, [84, 126, 30, 35, 42])),
    ('individual weights 90 and 120', 'changed outcome', lambda d: swap_row(d, [90, 120, 30, 35, 42])),
    ('block weights changed, same total', 'changed outcome', lambda d: swap_row(d, [85, 125, 36, 28, 42])),
    ('one weight raised', 'total', lambda d: swap_row(d, [86, 125, 30, 35, 42])),
    ('one vector removed', 'count', lambda d: d['weights'].pop()),
    ('one vector repeated', 'duplicate', lambda d: swap_row(d, d['weights'][1])),
    ('quota 209', 'quota', lambda d: d.update(quota=209)),
    ('a block of 4 instead of 5', 'sizes', lambda d: d.update(sizes=[1, 1, 7, 6, 4])),
]

if __name__ == '__main__':
    text = Path(__file__).with_name('certificate20.json').read_text()
    for name, reason, change in DAMAGE:
        data = json.loads(text)
        change(data)
        try:
            check(data)
        except ValueError as error:
            if not str(error).startswith(reason):
                raise
            print(f'Rejected: {name} ({error})')
        else:
            raise RuntimeError('accepted: ' + name)
