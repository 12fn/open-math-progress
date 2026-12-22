import sys; from starbound import both; from cata import balanced
w = 0; k = 0; T = dict(tuple(map(int, l.split())) for l in open('../bounds.txt'))
for l in open('dp3.log'):
    h, v = map(int, l.split()); b = both([x+1 for x in balanced(h)])[0]; assert v < b; w = max(w, (v/b)); k += 1
    if h in T: assert T[h] == v
    if h > 120: print(h, v, round(v/b, 5))
print('sizes', k, 'worst ratio', w)
