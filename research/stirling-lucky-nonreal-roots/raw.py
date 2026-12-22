"""Enumerate legal words left to right and park literally, without pair insertion."""
from pathlib import Path
from collections import Counter

def enumerate_words(n):
    word = []
    counts = Counter()
    left = [0]+[2]*n
    def visit():
        if len(word)==2*n:
            free = set(range(1,2*n+1))
            wins = 0
            for a in word:
                spot = a
                while spot<=2*n and spot not in free:
                    spot += 1
                free.remove(spot)
                wins += spot==a
            counts[wins] += 1
            return
        for a in range(1,n+1):
            if not left[a]:
                continue
            if left[a]==1 and any(t<a for t in word[word.index(a)+1:]):
                continue
            # No smaller letter can lie inside a still open pair.
            if any(v==1 for v in left[a+1:]):
                continue
            left[a] -= 1
            word.append(a)
            visit()
            word.pop()
            left[a] += 1
    visit()
    return counts

for line in Path('rows.txt').read_text().splitlines()[:7]:
    n,*a = map(int,line.split())
    c = enumerate_words(n)
    assert c==Counter(dict(enumerate(a,1)))
    print(n, sum(c.values()), 'words verified')
