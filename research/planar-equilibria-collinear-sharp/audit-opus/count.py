"""Independent certified count of planar equilibria
   X = sum_i m_i (X - c_i)/|X - c_i|^3,  X != c_i
by interval branch-and-bound with Krawczyk uniqueness tests.
Interval ops round outward by one ulp after every IEEE op (+,-,*,/,sqrt), so
exclusions and Krawczyk inclusions are rigorous enclosures.
Sites are excluded with the bound m_i/r^2 <= K (K = enclosure of |X - other terms|).
Outputs the number of certified distinct zeros, or UNRESOLVED if any box is left."""
import math, random, sys, json
INF = math.inf
nd = lambda x: math.nextafter(x, -INF)
nu = lambda x: math.nextafter(x, INF)

def iadd(a, b): return (nd(a[0]+b[0]), nu(a[1]+b[1]))
def isub(a, b): return (nd(a[0]-b[1]), nu(a[1]-b[0]))
def imul(a, b):
    p = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return (nd(min(p)), nu(max(p)))
def isq(a):
    lo, hi = a
    if lo >= 0: return (nd(lo*lo), nu(hi*hi))
    if hi <= 0: return (nd(hi*hi), nu(lo*lo))
    return (0.0, nu(max(lo*lo, hi*hi)))
def idivpos(a, b):  # b > 0
    assert b[0] > 0
    p = (a[0]/b[0], a[0]/b[1], a[1]/b[0], a[1]/b[1])
    return (nd(min(p)), nu(max(p)))
def isqrt(a): return (nd(math.sqrt(max(a[0], 0.0))), nu(math.sqrt(a[1])))
def iscale(c, a):  # float c * interval
    p = (c*a[0], c*a[1]); return (nd(min(p)), nu(max(p)))
def pt(x): return (x, x)

def terms(box, cx, cy, m, skip=None):
    """enclosures of F1, F2, J11, J12, J22 summed over sites (except skip). Requires box avoid sites."""
    X, Y = box
    F1, F2 = X, Y
    J11, J12, J22 = pt(1.0), pt(0.0), pt(1.0)
    for i in range(len(m)):
        if i == skip: continue
        dx = isub(X, pt(cx[i])); dy = isub(Y, pt(cy[i]))
        r2 = iadd(isq(dx), isq(dy))
        if r2[0] <= 0: return None
        r = isqrt(r2); r3 = imul(r2, r); r5 = imul(r3, r2)
        a = idivpos(pt(m[i]), r3); b = idivpos(pt(3*m[i]), r5)
        F1 = isub(F1, imul(a, dx)); F2 = isub(F2, imul(a, dy))
        J11 = isub(J11, isub(a, imul(b, isq(dx))))
        J22 = isub(J22, isub(a, imul(b, isq(dy))))
        J12 = iadd(J12, imul(b, imul(dx, dy)))
    return F1, F2, J11, J12, J22

def contains0(a): return a[0] <= 0 <= a[1]

def F_float(x, y, cx, cy, m):
    f1, f2 = x, y; j11 = j22 = 1.0; j12 = 0.0
    for i in range(len(m)):
        dx, dy = x-cx[i], y-cy[i]; r2 = dx*dx+dy*dy; r = math.sqrt(r2)
        a = m[i]/(r2*r); b = 3*m[i]/(r2*r2*r)
        f1 -= a*dx; f2 -= a*dy; j11 -= a-b*dx*dx; j22 -= a-b*dy*dy; j12 += b*dx*dy
    return f1, f2, j11, j12, j22

def krawczyk(box, cx, cy, m):
    """returns 'unique', 'none', or None (undecided)."""
    X, Y = box
    c = ((X[0]+X[1])/2, (Y[0]+Y[1])/2)
    f1, f2, j11, j12, j22 = F_float(c[0], c[1], cx, cy, m)
    det = j11*j22-j12*j12
    if det == 0 or not math.isfinite(det): return None
    Yi = [[j22/det, -j12/det], [-j12/det, j11/det]]
    Fc = terms((pt(c[0]), pt(c[1])), cx, cy, m)
    JB = terms(box, cx, cy, m)
    if Fc is None or JB is None: return None
    F = [Fc[0], Fc[1]]
    J = [[JB[2], JB[3]], [JB[3], JB[4]]]
    d = [isub(X, pt(c[0])), isub(Y, pt(c[1]))]
    K = []
    for r in range(2):
        v = pt(c[r])
        v = isub(v, iadd(iscale(Yi[r][0], F[0]), iscale(Yi[r][1], F[1])))
        for k in range(2):
            # (I - Yi J)[r][k]
            e = pt(1.0 if r == k else 0.0)
            e = isub(e, iadd(iscale(Yi[r][0], J[0][k]), iscale(Yi[r][1], J[1][k])))
            v = iadd(v, imul(e, d[k]))
        K.append(v)
    B = [X, Y]
    if all(B[r][0] < K[r][0] and K[r][1] < B[r][1] for r in range(2)): return 'unique'
    if any(K[r][1] < B[r][0] or K[r][0] > B[r][1] for r in range(2)): return 'none'
    return None

def newton(x, y, cx, cy, m, it=60):
    for _ in range(it):
        f1, f2, j11, j12, j22 = F_float(x, y, cx, cy, m)
        det = j11*j22-j12*j12
        dx = (j22*f1-j12*f2)/det; dy = (-j12*f1+j11*f2)/det
        x -= dx; y -= dy
        if abs(dx)+abs(dy) < 1e-15*(1+abs(x)+abs(y)): break
    return x, y

def count(cx, cy, m, minw=1e-10, maxboxes=400000):
    n = len(m)
    R = 1 + sum(math.hypot(cx[i], cy[i]) + abs(m[i]) for i in range(n))  # |X| <= R (Lean lemma 'bounded')
    stack = [((-R, R), (-R, R))]
    roots = []; unresolved = 0; nbox = 0
    while stack:
        box = stack.pop(); nbox += 1
        if nbox > maxboxes: return None, 'too many boxes'
        X, Y = box
        w = max(X[1]-X[0], Y[1]-Y[0])
        site = [i for i in range(n) if X[0] <= cx[i] <= X[1] and Y[0] <= cy[i] <= Y[1]]
        # also treat boxes whose distance enclosure to a site touches 0
        handled = False
        if site:
            if len(site) == 1:
                i = site[0]
                T = terms(box, cx, cy, m, skip=i)
                if T is not None:
                    Kb = max(abs(T[0][0]), abs(T[0][1])) + max(abs(T[1][0]), abs(T[1][1]))  # >= |X - others|_2
                    dmax = math.hypot(max(cx[i]-X[0], X[1]-cx[i]), max(cy[i]-Y[0], Y[1]-cy[i]))
                    # zero needs m_i / r^2 <= Kb, i.e. r >= sqrt(m_i/Kb); exclude if dmax < that
                    if Kb > 0 and nu(dmax) < nd(math.sqrt(nd(m[i]/nu(Kb)))) * (1-1e-12):
                        continue
            handled = True
        if not handled:
            T = terms(box, cx, cy, m)
            if T is None: handled = True
            elif not (contains0(T[0]) and contains0(T[1])):
                continue
            else:
                # inflate box by 10% for Krawczyk
                ex = 0.05*(X[1]-X[0]); ey = 0.05*(Y[1]-Y[0])
                big = ((X[0]-ex, X[1]+ex), (Y[0]-ey, Y[1]+ey))
                kb = krawczyk(big, cx, cy, m) if all(
                    not (big[0][0] <= cx[i] <= big[0][1] and big[1][0] <= cy[i] <= big[1][1]) for i in range(n)) else None
                if kb == 'none': continue
                if kb == 'unique':
                    c = ((X[0]+X[1])/2, (Y[0]+Y[1])/2)
                    r = newton(c[0], c[1], cx, cy, m)
                    if not (big[0][0] <= r[0] <= big[0][1] and big[1][0] <= r[1] <= big[1][1]):
                        return None, 'newton left box'
                    roots.append((r, big))
                    continue
        if w < minw:
            unresolved += 1; continue
        if X[1]-X[0] >= Y[1]-Y[0]:
            mid = (X[0]+X[1])/2; stack += [((X[0], mid), Y), ((mid, X[1]), Y)]
        else:
            mid = (Y[0]+Y[1])/2; stack += [(X, (Y[0], mid)), (X, (mid, Y[1]))]
    if unresolved: return None, 'unresolved %d' % unresolved
    # dedupe: two records are the same root iff Newton points coincide (each big box has exactly one root)
    pts = []
    for (r, big) in roots:
        if not any(abs(r[0]-q[0]) < 1e-9*(1+abs(q[0])) and abs(r[1]-q[1]) < 1e-9*(1+abs(q[1])) for q in pts):
            pts.append(r)
    return len(pts), sorted(pts)

if __name__ == '__main__':
    print(count([-1.0, 1.0], [0.0, 0.0], [1.0, 1.0]))
