"""Read a certificate and announce matches using the original player numbers.

Run 'python3 checks/play.py 11.dag' and enter the winner's number at each step.
For a saved prefix, use 'python3 checks/play.py 11.dag < winners.txt', one number per line.
Use verify.sh to verify the entire policy before relying on it.
"""
import argparse
from pathlib import Path
import struct
import sys


def play(label, results):
    data = Path(label).read_bytes()
    n, records = struct.unpack_from('<II', data)
    width = 10 + 2*n
    if len(data) != 8 + records * width:
        raise ValueError('Unexpected certificate size')
    current = 0
    names = list(range(1, n+1))
    score = [0] * (n+1)
    remaining = [n-1] * (n+1)
    seen = set()

    def interval(i):
        return f'{i} [{score[i]},{score[i]+remaining[i]}]'

    for number in range(1, n*(n-1)//2+1):
        off = 8 + current * width
        pair = [names[x] for x in data[off:off+2]]
        a, b = pair
        if a == b or tuple(sorted(pair)) in seen:
            raise ValueError('Unavailable match')
        seen.add(tuple(sorted(pair)))
        print(f'Game {number}   {interval(a)} vs {interval(b)}', flush=True)
        for x in pair:
            possible = [y for y in range(1,n+1) if x != y and
                        score[x] <= score[y]+remaining[y] and
                        score[y] <= score[x]+remaining[x]]
            if not possible:
                raise ValueError('Missing witness')
            print(f'  {x} can change comparison with', *possible, flush=True)
        if results.isatty():
            print('Enter winner', flush=True)
        answer = results.readline()
        if not answer:
            return
        winner = int(answer)
        if winner not in pair:
            raise ValueError('Winner must be one of the two participants')
        score[winner] += 1
        remaining[a] -= 1
        remaining[b] -= 1
        branch = off + 2 + pair.index(winner) * (4+n)
        current, = struct.unpack_from('<I', data, branch)
        new = [None] * n
        for old, destination in enumerate(data[branch+4:branch+4+n]):
            new[destination] = names[old]
        names = new
    if current != 0xffffffff:
        raise ValueError('Missing terminal reference')
    print('Final standings')
    for i in sorted(names, key=lambda x: (-score[x], x)):
        print(f'Player {i}   {score[i]} points')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('label', metavar='FILE')
    play(parser.parse_args().label, sys.stdin)
