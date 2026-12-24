"""python3 cnf.py a b c n > file.cnf : a CNF that is satisfiable exactly if the point set of PROOF.md, Section 3 exists with n points.
Variables x[i][p][k]: point p has the value k in coordinate i. s[i][p,q]: p and q are within 1 in coordinate i.
Without loss of generality: point k = 0, ..., c has the value k in the last coordinate, the other points are sorted by the last
coordinate, and point 0 lies in the lower half of the first two coordinates (reflection)."""
import sys
def cnf(d, n):
    m = 0; C = []
    def new():
        nonlocal m; m += 1; return m
    x = [[[new() for k in range(d[i] + 1)] for p in range(n)] for i in range(3)]
    for i in range(3):
        for p in range(n):
            C.append(x[i][p][:]); C += [[-x[i][p][k], -x[i][p][l]] for k in range(d[i] + 1) for l in range(k)]      # exactly one value
        C += [[x[i][p][k] for p in range(n)] for k in range(d[i] + 1)]                                                # P1: every value occurs
    for p in range(n):
        for q in range(p):
            s = [new() for _ in range(3)]; C.append(s)                                                                # P2
            C += [[-s[i], -x[i][p][k], -x[i][q][l]] for i in range(3) for k in range(d[i] + 1) for l in range(d[i] + 1) if abs(k - l) > 1]
    C += [[x[2][k][k]] for k in range(d[2] + 1)]
    C += [[-x[i][0][k]] for i in (0, 1) for k in range(d[i] + 1) if 2 * k > d[i]]
    C += [[-x[2][p-1][k], -x[2][p][l]] for p in range(d[2] + 2, n) for k in range(d[2] + 1) for l in range(k)]
    return m, C
if __name__ == '__main__':
    a, b, c, n = map(int, sys.argv[1:5]); m, C = cnf((a, b, c), n)
    print('p cnf', m, len(C)); print('\n'.join(' '.join(map(str, y)) + ' 0' for y in C))
