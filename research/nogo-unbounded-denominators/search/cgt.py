from functools import cache
from fractions import Fraction as F
games=[((),())]
values=[F(0)]
lookup={games[0]:0}
@cache
def le(a,b):
    if a==b:return True
    if values[a]!=None and values[b]!=None:return values[a]<=values[b]
    return not(any(le(b,l) for l in games[a][0]) or any(le(r,a) for r in games[b][1]))
def reduce(a,b):
    x=[i for i in a if all(i==j or not le(i,j) for j in a)]
    y=[i for i in b if all(i==j or not le(j,i) for j in b)]
    return tuple(sorted(x)),tuple(sorted(y))
@cache
def mk1(l,r):
    l,r=reduce(l,r)
    if (l,r) in lookup:return lookup[l,r]
    g=len(games);games.append((l,r));values.append(None)
    for c,opts in enumerate([l,r]):
        for i in opts:
            for j in games[i][1-c]:
                if le(j,g) if not c else le(g,j):
                    repl=(set(opts)-{i})|set(games[j][c])
                    return mk(l,repl) if c else mk(repl,r)
    lookup[l,r]=g
    if all(values[i]!=None for i in l+r) and (not l or not r or values[l[0]]<values[r[0]]):
        a=values[l[0]] if l else -10000
        b=values[r[0]] if r else 10000
        d=1
        while int(a*d//1)+1>=b*d:d*=2
        values[g]=F(0) if a<0<b else F(int(a*d//1)+1,d) if a>=0 else F(-int(-b*d//1)-1,d)
    return g
def mk(l,r):return mk1(tuple(sorted(set(l))),tuple(sorted(set(r))))
@cache
def add(x,y):
    if not x or not y:return x+y
    if x>y:return add(y,x)
    return mk(*[[add(a,y) for a in games[x][c]]+[add(x,b) for b in games[y][c]] for c in [0,1]])
def show(x):
    if values[x]!=None:return str(values[x])
    if games[x]==((0,),(0,)):return '*'
    return '{'+'|'.join(','.join(map(show,opt)) for opt in games[x])+'}'
@cache
def path(s):
    return mk(*[[add(path(s[:max(0,i-1)]),path(s[i+2:])) for i,a in enumerate(s) if a==c] for c in 'LR'])
if __name__=='__main__':
    for i in range(1,6):
        print(show(path('L'+'LR'*i)))
    for s in ['LLRRLRRLLRRRL','LLRRLLLR','LLRRL']:
        print(s,show(path(s)))
