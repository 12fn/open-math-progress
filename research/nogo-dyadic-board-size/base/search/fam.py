"""Inspect the tree that suggested the chain, with and without an LL tail."""
import cgt
from tree import graft, grafts, nice, root, val

extension = next(t for t in grafts(5) if nice(t) == 'L(L(L(R(x)),R))')

def chain(n, tail):
    if n == 0:
        return tail
    # A terminal D takes the place of R(x) when the tail is empty.
    if not tail:
        tail = root(0, root(0, root(0, root(1)), root(1)))
        n -= 1
    for _ in range(n):
        tail = graft(tail, extension)
    return tail

if __name__ == '__main__':
    print("n  with LL tail  without tail")
    for n in range(1, 8):
        print(n, *(cgt.show(val(chain(n,tail))) for tail in (root(0,root(0)), ())))
