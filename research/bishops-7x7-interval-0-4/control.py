"""Small independent check of the witness and the source's [0,3] example."""
from collections import Counter
from pathlib import Path

def read(rows):
    if len(rows) != 7 or any(len(s) != 7 or set(s)-set('.B') for s in rows):
        raise ValueError('invalid 7x7 board')
    return {(r,c) for r,row in enumerate(rows) for c,x in enumerate(row) if x=='B'}

def profile(rows, block=True):
    bs = read(rows)
    result = Counter()
    for r in range(7):
        for c in range(7):
            if (r,c) in bs:
                continue
            attackers = [(s-r,t-c) for s,t in bs if abs(s-r)==abs(t-c)]
            directions = {(a>0,b>0) for a,b in attackers}
            result[len(directions if block else attackers)] += 1
    return dict(sorted(result.items()))

def check(rows, target):
    if profile(rows) != target:
        raise ValueError('wrong attack profile')
    print(len(read(rows)), 'bishops, frequencies', target)

# Transcribed from the 7x7 Bishops row 0, column 3 (GS), 1111.html.
control = ['.BB.B..', 'BBBB...', 'B......', '...B...', '......B', '...BBBB', '..B.BB.']
board = Path('census.txt').read_text(encoding='ascii').splitlines()[-7:]
for rows,target in [(control,{i:8 for i in range(4)}),(board,{i:6 for i in range(5)})]:
    check(rows,target)
    damaged = rows.copy()
    damaged[0] = rows[0][1]+rows[0][0]+rows[0][2:]
    try:
        check(damaged,target)
    except ValueError as exc:
        if str(exc) != 'wrong attack profile':
            raise
        print('rejected moved bishop')
    else:
        raise RuntimeError('accepted mutation')
if profile(control,False) == profile(control):
    raise RuntimeError('control ambiguous')
print('control without blocking', profile(control,False))
