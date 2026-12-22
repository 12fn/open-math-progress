"""Check the numerical statements against the output and the literal recount."""
import ast
from math import comb
from pathlib import Path
from checker import LIMIT, require


def result_lines(log):
    for line in Path(log).read_text().splitlines():
        if line.startswith('n='):
            prefix, body = line.split(' histogram ')
            (n, b, count) = (int(w.split('=')[1]) for w in prefix.split())
            yield n, b, count, dict(tuple(map(int, w.split('='))) for w in body.split())


def recounts(log):
    result = {}
    for line in Path(log).read_text().splitlines():
        if line.startswith('recount '):
            _, path, count, tail = line.split(' ', 3)
            result[path] = (int(count), ast.literal_eval(tail.split(' seconds')[0]))
    return result


def audit(full):
    prefix, report, log = ('data/all','data/all.log','data/recount-all.log') if full else (
        'data/n','data/search.log','data/recount.log')
    checks = recounts(log)
    data = list(result_lines(report))
    require([r[0] for r in data] == list(range(4, 7 if full else 11)), 'orders')
    for n, b, count, freq in data:
        path = f'{prefix}{n}.txt'
        require(b == (comb(n, 4) if full else LIMIT[n]), 'cutoff')
        require(sum(freq.values()) == count and max(freq) <= b, 'histogram')
        require((count, freq) == checks[path], ('C++/Python disagreement', path))
        print('PASS', path, count, 'min', min(freq))
    return {n: min(f) for n, _, _, f in data}


if __name__ == '__main__':
    audit(True)
    minima = audit(False)
    for n in range(5,12):
        left = (n-4)*LIMIT[n]
        right = minima[n-1]+(n-1)*(LIMIT[n-1]+1)
        require(left < right, ('cutoff inequality', n))
        print('Two deletions', n, left, '<', right)
    for n, b, count, freq in result_lines('data/plants.log'):
        require((count, freq) == recounts('data/plants.log')['data/recovered10.txt'], 'plant recount')
