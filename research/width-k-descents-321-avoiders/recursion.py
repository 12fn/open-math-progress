"""Rows indexed by length. Coefficients are in ascending degree."""
from math import comb


def rows(k, n):
    assert k >= 1 and n >= 0
    # A cell (height, prefix) carries a polynomial, stored sparsely.
    layer = {(0, 0): {0: 1}}
    yield [1]
    for m in range(1, n+1):
        new = {}
        running = {}
        for (j, bits), poly in layer.items():
            tail = bits >> 1
            # Prepend a nonrecord, or a record ending at height j.
            down = new.setdefault((j+1, (1 << (k-1)) | tail), {})
            shift = int(bits & 1 and bits.bit_count() <= j)
            for d, a in poly.items():
                down[d] = down.get(d, 0) + a
            record = new.setdefault((j, tail), {})
            for d, a in poly.items():
                record[d+shift] = record.get(d+shift, 0) + a
        # A jump ending at j can start at every h <= j.
        for h in reversed(range(m)):
            for tail in range(1 << min(k-1, m-1)):
                bits = tail << max(0, k-m)
                acc = running.setdefault(bits, {})
                for d, a in new.get((h, bits), {}).items():
                    acc[d] = acc.get(d, 0) + a
                if acc:
                    new[h, bits] = acc.copy()
        layer = new
        row = [0]*(max(m-k, 0)+1)
        for (h, bits), poly in layer.items():
            if h == 0:
                for d, a in poly.items():
                    row[d] += a
        assert sum(row) == comb(2*m, m)//(m+1)
        yield row


if __name__ == '__main__':
    for width in (1, 2, 3, 4, 5):
        for length, a in enumerate(rows(width, 20)):
            if length in (8, 12, 20):
                print('k', width, 'n', length, a)
