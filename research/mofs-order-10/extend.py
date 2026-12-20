"""Write a k-MOFS(n) at n=10+4B, using certified ingredients."""
import sys
from pathlib import Path
from itertools import product

ROOT = Path(__file__).resolve().parent / 'cert'
DIRECTIONS = ('0011','0101','0110')


def lines(name):
    return (ROOT/name).read_text().splitlines()


def long_rows(m):
    sizes = []
    while m > 28:
        sizes.append(16)
        m -= 16
    sizes.append(m)
    return [''.join(parts) for parts in zip(*(lines(f'H{s}')[:14] for s in sizes))]


def extend(n, seed):
    if n < 10 or n % 4 != 2 or len(seed)>42:
        raise ValueError('require n=10+4B and at most 42 seed squares')
    if n==10:
        yield from seed
        return
    if n==14:
        vectors = lines('split24')
    else:
        vectors = long_rows((n*n-100)//8)
    for base,(v,h) in zip(seed,product(vectors,DIRECTIONS)):
        z = ['?']*(n*n)
        for i in range(10):
            z[i*n:i*n+10] = base[10*i:10*i+10]
        if n==14:
            for i in range(10):
                for j in range(4):
                    z[i*n+10+j] = str(int(v[i])^int(h[j]))
            for j in range(14):
                for i in range(4):
                    z[(10+i)*n+j] = str(int(v[10+j])^int(h[i]))
        else:
            p = 0
            for i in range(0,10,2):
                for j in range(10,n,4):
                    for r in range(2):
                        for s in range(4):
                            z[(i+r)*n+j+s]=str(r^int(h[s])^int(v[p]))
                    p+=1
            for i in range(10,n,4):
                for j in range(0,n,2):
                    for r in range(4):
                        for s in range(2):
                            z[(i+r)*n+j+s]=str(s^int(h[r])^int(v[p]))
                    p+=1
            if p!=len(v):
                raise ValueError('tile count')
        yield ''.join(z)


if __name__ == '__main__':
    for square in extend(int(sys.argv[1]),lines(sys.argv[2])):
        print(square)
