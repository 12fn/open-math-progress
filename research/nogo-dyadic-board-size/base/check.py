"""Standalone NoGo proof checker. Requires Python 3.10+, standard library only."""
from fractions import Fraction
from functools import cache
from pathlib import Path
import json
import sys

def require(test, msg):
    if not test:
        raise ValueError(msg)

def geometry(n):
    near = []
    for i in range(n*n):
        y,x = divmod(i,n)
        near.append([v*n+u for v,u in ((y-1,x),(y,x+1),(y+1,x),(y,x-1))
                     if 0<=v<n and 0<=u<n])
    @cache
    def legal(pos):
        # Work from all liberties inward. Every stone must be reached
        # along stones of its own colour starting next to a vacancy.
        reached = set()
        stack = []
        for k,col in enumerate(pos):
            if col == '.':
                stack.extend(j for j in near[k] if pos[j]!='.')
        while stack:
            i = stack.pop()
            if i in reached:
                continue
            reached.add(i)
            stack.extend(j for j in near[i] if j not in reached and pos[j]==pos[i])
        return len(reached) + pos.count('.') == n*n
    return legal

def put(s,i,c):
    return s[:i]+c+s[i+1:]

def validate(data,expected):
    rows = data['board']
    n = len(rows)
    require(type(rows)==list and n>=2 and all(type(r)==str and len(r)==n
            and set(r)<=set('.XO') for r in rows),'bad square')
    initial = ''.join(rows)
    holes = [i for i,c in enumerate(initial) if c=='.']
    legal = geometry(n)
    order = 'OX' if initial.count('O')>initial.count('X') else 'XO'
    pos = '.'*(n*n)
    for t,k in enumerate(data['history']):
        require(type(k)==int and 0<=k<n*n and pos[k]=='.','bad history')
        pos = put(pos,k,order[t%2])
        require(legal(pos),'illegal setup step')
    require(pos==initial and (expected!=7 or pos.count('X')==pos.count('O')),'wrong setup')
    require(type(data['sixteenths'])==int and data['sixteenths']==expected
            and 0<expected<16 and expected%2==1, 'wrong target')
    target = Fraction(expected,16)
    # Right (O) challenges q <= G. Left (X) challenges G <= q.
    # The recorded Boolean for each key is the truth of that inequality.
    proved = {}
    @cache
    def moves(s,side):
        b = list(initial)
        for i,c in zip(holes,s):
            b[i]=c
        board = ''.join(b)
        require(legal(board),'illegal node')
        return {j:put(s,j,side) for j,i in enumerate(holes)
                if s[j]=='.' and legal(put(board,i,side))}
    for word,units,side,refute in data['strategy']:
        require(type(word)==str and len(word)==len(holes) and set(word)<=set('.XO')
                and type(units)==int and 0<=units<=16 and side in ('X','O'), 'bad node')
        q = Fraction(units,16)
        key = word,q,side
        require(key not in proved,'duplicate')
        other = 'O' if side=='X' else 'X'
        tests = {j:(w,q,other) for j,w in moves(word,side).items()}
        # q^R for G <= q, q^L for q <= G.
        if q.denominator>1:
            tests['q'] = word,q+Fraction(1 if side=='X' else -1,q.denominator),other
        elif q==1 and side=='O':
            tests['q'] = word,Fraction(0),other
        if refute is None:
            require(all(proved.get(v) is False for v in tests.values()), 'unanswered challenge')
        else:
            require((type(refute)==int or refute=='q') and refute in tests and
                    proved.get(tests[refute]) is True,'invalid refutation')
        proved[key] = refute is None
    for side in 'XO':
        require(proved.get(('.'*len(holes),target,side)) is True,'missing root inequality')
    return f'{n}x{n} = {target}, {len(proved)} comparison nodes, {len(data["history"])} setup moves ({order[0]} first)'

cases = {'small':15,'chain':7}
if __name__=='__main__':
    for name in sys.argv[1:] or cases:
        print(name, validate(json.loads(Path('cert',name+'.json').read_text()),cases[name]))
