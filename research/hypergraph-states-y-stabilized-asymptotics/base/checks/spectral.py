"""Independent exact verification of the alternating formula by cyclotomic traces."""
import json
import sys


def reject(why):
    raise ValueError(why)


def times(poly, sign):
    # Multiply by 2 + sign*(X+1/X) modulo X^h+1.
    left = [-poly[-1]] + poly[:-1]
    right = poly[1:] + [-poly[0]]
    return [2*c + sign*(a+b) for a, b, c in zip(left, right, poly)]


def expected(d, n):
    h = d//2
    # d*w_1 = -4 i (X+X^3+...+X^(h-1)), i=X^(h/2).
    start = [0]*h
    for j in range(1, h, 2):
        q, e = divmod(h//2 + j, h)
        start[e] -= 4*(-1)**q
    result = [0]*(n+1)
    for v in range(n//2+1):
        poly = start
        for _ in range(n//2-v):
            poly = times(poly, 1)
        for _ in range(v):
            poly = times(poly, -1)
        # Half the field trace divided by d, i.e. constant term / 4.
        c, rem = divmod(poly[0], 4)
        if rem:
            reject('nonintegral trace')
        if v == 0 and c <= 0:
            reject('delta')
        result[2*v] = (-1)**(n//d+v) * c
    result[0] += 1 << (n-1)
    result[n] += 1 << (n-1)
    return result


def verify(data):
    if type(data) is not list:
        reject('format')
    it = iter(data)
    count = total = 0
    for d in [16, 32, 64, 128, 256]:
        n = d + d//2
        while n <= 400:
            row = next(it, None)
            if type(row) is not list or len(row) != 4 or type(row[-1]) is not list:
                reject('record')
            if any(type(x) is not int for x in row[:3]+row[-1]):
                reject('integer')
            a = expected(d, n)
            win = 0 if a[0] > a[n] else n
            if row != [d.bit_length()-1, n, win, a]:
                reject(f'spectrum or index {n}')
            count += 1
            total += n+1
            n += d
    if list(it):
        reject('extra')
    print(f'Cyclotomic PASS, {count} states, {total} coefficients')


if __name__ == "__main__":
    try:
        with open(sys.argv[1], encoding="ascii") as src:
            verify(json.load(src))
    except (ValueError, TypeError, IndexError) as e:
        sys.exit("REJECT " + str(e))
