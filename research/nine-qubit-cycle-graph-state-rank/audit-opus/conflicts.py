"""Audit: conflict positions of every table word against the other words with the same letter at 0."""
rows = [l.split() for l in open('indep_exact.py').read().split('table = """')[1].split('"""')[0].splitlines()]
words = {}
for a, w1, w2 in rows:
    A = a; B = ''.join(str(i) for i in range(1, 9) if str(i) not in a)
    words[w1] = A; words[w2] = B
def conf(w, v):
    return {i for i in range(1, 9) if w[i] != 'I' and v[i] != 'I' and w[i] != v[i]}
for w, side in words.items():
    others = [v for v in words if v[0] == w[0] and v != w]
    c = sorted(set().union(*[conf(w, v) for v in others]) if others else set())
    print(w, 'side', side, 'conflict positions', c)
