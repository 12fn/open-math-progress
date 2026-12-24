"""The substitution of Section 4: build it from the two pieces and compare with blocks.txt.

  python3 blocks.py           build, compare with blocks.txt, print the lengths and the SHA-256 value
  python3 blocks.py --write   write blocks.txt

blocks.txt has six lines. Lines 1-3 are the blocks H0, H1, H2, each of 1080 letters.
Lines 4-6 are their marked gaps. The number g stands for the gap with g letters of the block on its left,
so 0 is the gap just before the block."""
import hashlib
import sys
from pathlib import Path

E = {1: '021201210201021012102120210201021201210120102012021201021012102120210201021012021201210120',
     2: '021201210201021012102120210201021201210120102012021201210201021012102120210120102012021201'}
G = {1: [0, 9, 12, 15, 18, 21, 24, 27, 30, 39, 42, 45, 48, 51, 60, 63, 66, 69, 78, 81, 84, 87],
     2: [0, 9, 12, 15, 18, 21, 24, 27, 30, 39, 42, 45, 48, 57, 60, 63, 66, 69, 72, 81, 84, 87]}
ROWS = ['111112112112', '111211121112', '112111112112']


def need(ok, what):
    if not ok:
        print('FAILED:', what)
        sys.exit(1)


def build(row):
    word, marks, shift = '', [], 0
    for d in map(int, row):
        marks += [len(word) + g for g in G[d]]
        word += ''.join(str((int(c) + shift) % 3) for c in E[d])
        shift = (shift + d) % 3
    need(shift == 0, 'the shifts of a row add up to 0 modulo 3')
    return word, marks


def main():
    blocks = [build(row) for row in ROWS]
    for word, marks in blocks:
        need(len(word) == 1080 and set(word) == set('012'), 'block length')
        need(len(set(marks)) == 264 and marks == sorted(marks) and marks[-1] < 1080, '264 different marks')
    text = '\n'.join([w for w, m in blocks] + [' '.join(map(str, m)) for w, m in blocks]) + '\n'
    path = Path(__file__).with_name('blocks.txt')
    if sys.argv[1:] == ['--write']:
        path.write_text(text)
    data = path.read_bytes()
    need(data == text.encode(), 'blocks.txt agrees with the pieces')
    print('blocks.txt: three blocks of 1080 letters with 264 marked gaps each, equal to the assembled pieces')
    print('sha256', hashlib.sha256(data).hexdigest())


main()
