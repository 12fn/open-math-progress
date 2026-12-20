"""Build strategies in G - q. Board moves are computed with bit sets."""
import json
from functools import cache
from pathlib import Path

def panel(n):
    w = 6*n
    rows = ['.O'+'X'*(w-2),'X'*w,'OXOXOO'*n,'OX.XOO'*n,'.O.O..'*n,'XOXOXO'*n]
    for i in (2,3):
        rows[i] = 'X' + rows[i][1:]
    return rows

def chain(n):
    rows = panel(n)
    w = len(rows[0])
    h = w - 6
    extra = (w*h + 7*n + 1)//2
    return [''.join('O' if x*h+y<extra else 'X' for x in range(w)) for y in range(h)] + rows

def reverse(s):
    return s.translate(str.maketrans('XO','OX'))

def square(k, n, m):
    """k pairs of panels, each with n positive and m negative tiles."""
    bottom = ['']*7
    for j in range(2*k):
        size = m if j%2 else n
        part = ['X'*(size*6)] + panel(size)
        for y,line in enumerate(part):
            if j:
                gap = 'XX' if y==6 else 'XO'
                bottom[y] += gap if j%2 else reverse(gap)
            bottom[y] += reverse(line) if j%2 else line
    floor = ''.join(bottom)
    if (len(bottom[0])-floor.count('.'))%2:
        bottom = [line+'O' for line in bottom]
    side = len(bottom[0])
    h = side-7
    nx = (side**2-floor.count('.'))//2 - floor.count('X')
    return [''.join('X' if x*h+y<nx else 'O' for x in range(side)) for y in range(h)] + bottom

def dyadic(p,e):
    """Return the rows for p / 2**e, e nonnegative."""
    if e<0:
        raise ValueError(e)
    if not p:
        return square(1,2,2)
    if e<3:
        p <<= 3-e
        e = 3
    result = square(abs(p),e-1,e-2)
    return result if p>0 else [reverse(r) for r in result]

def certify(rows, target, name):
    width = len(rows[0])
    flat = ''.join(rows)
    def bitset(c):
        return sum(1<<i for i,x in enumerate(flat) if x==c)
    full = (1<<len(flat))-1
    edge = full // ((1<<width)-1)
    def grow(s):
        return (((s & ~edge)>>1) | ((s<<1)&~edge) | s>>width | s<<width) & full
    def group(seed, stones):
        while True:
            more = grow(seed) & stones & ~seed
            if not more:
                return seed
            seed |= more
    def live(s, empty):
        return bool(grow(s) & empty)
    free = [1<<j for j,s in enumerate(flat) if s=='.']
    @cache
    def moves(x,o,t):
        my,opp = (o,x) if t else (x,o)
        empty = full ^ (x|o)
        out = []
        for j,b in enumerate(free):
            if b&empty and live(group(b,my|b), empty^b):
                touch = grow(b) & opp
                while touch:
                    enemy = group(touch & -touch,opp)
                    if not live(enemy, empty^b):
                        break
                    touch &= ~enemy
                else:
                    out.append((j,x if t else x|b,o|b if t else o))
        return out
    # q is scaled by 16. On Left's turn a move in -q increases q.
    def children(x,o,q,t):
        if (0<q<16) or (q==16 and t):
            yield 'q', (x,o,q+(-1 if t else 1)*(q&-q),1-t)
        for j,a,b in moves(x,o,t):
            yield j,(a,b,q,1-t)
    @cache
    def win(state):
        return any(not win(s) for a,s in children(*state))
    table = {}
    def visit(state):
        if state in table: return
        x,o,q,t = state
        answer = None
        for action,s in children(*state):
            if not win(s):
                visit(s)
                answer = action
                break
            if not win(state):
                visit(s)
        word = ''.join('X' if b&x else 'O' if b&o else '.' for b in free)
        table[state] = [word,q,'XO'[t],answer]
    for t in [0,1]:
        root = bitset('X'),bitset('O'),target,t
        if win(root): raise ValueError('incorrect value')
        visit(root)
    locs = {c:[j for j,s in enumerate(flat) if s==c] for c in 'XO'}
    order = 'OX' if len(locs['O'])>len(locs['X']) else 'XO'
    history = [locs[order[t%2]][t//2] for t in range(len(flat)-len(free))]
    data = dict(board=rows,history=history,sixteenths=target,strategy=list(table.values()))
    raw = json.dumps(data, separators=(',',':')).replace('],[','],\n[')+'\n'
    if len(raw)>=5_000_000: raise ValueError('too large')
    print(name,len(table),len(raw),flush=True)
    Path('cert',name+'.json').write_text(raw)

if __name__ == '__main__':
    certify(['XO.X','XO..','....','OXOO'],15,'small')
    certify(chain(3),7,'chain')
    Path('cert/unit.json').write_text(json.dumps(dict(board=dyadic(1,4),
        components=[7,-6],sixteenths=1),indent=2)+'\n')
