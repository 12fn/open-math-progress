"""Independent check using F_3[w]/(w^2-w-1) and direct integer sums."""
from itertools import product
import sys

# Convert the certificate's i to w+1. Its square is -1.
def pair(x):
    return ((x % 3 + x // 3) % 3, x // 3)

def term(x, y):
    a,b = x
    c,d = y
    return a*c + b*d, a*d + b*c + b*d

def check(path):
    matrix = open(path,'rb').read().splitlines()
    if len(matrix)!=4 or any(len(s)!=30 or not all(48<=x<=56 for x in s) for s in matrix):
        raise ValueError('expected four rows of 30 base-nine digits')
    columns = [tuple(pair(x-48) for x in col) for col in zip(*matrix)]
    # Tiny lookup table of unreduced contributions, including all messages.
    alphabet = list(product(range(3),repeat=2))
    table = {x:{y:term(x,y) for y in alphabet} for x in alphabet}
    mins = [31,31]
    for msg in product(alphabet,repeat=4):
        if not any(x or y for x,y in msg):
            continue
        w = 0
        for j,column in enumerate(columns):
            a,b = 0,0
            for u,v in zip(msg,column):
                r,s = table[u][v]
                a += r
                b += s
            if a%3 or b%3:
                w += 1
            if j>=28:
                mins[j-28] = min(mins[j-28],w)
    if mins != [23,24]:
        raise ValueError('wrong distances or deficient rank: '+str(mins))
    print('Verified dimensions 4 and minimum weights 23 (length 29), 24 (length 30).')
if __name__ == '__main__':
    check(sys.argv[1])
