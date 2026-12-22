"""Compare coefficients of formal distances, with no choice of metric."""
from collections import Counter
from itertools import permutations, combinations
from math import factorial

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def edge(i, j):
    assert i != j
    return (i, j) if i < j else (j, i)


def via(c, a, b, k):
    """Accumulate d(a,b)-d(a,k)-d(k,b)."""
    c[edge(a,b)] += 1
    c[edge(a,k)] -= 1
    c[edge(k,b)] -= 1


def potential(R, L):
    return Counter(edge(r,l) for a,r in enumerate(R) for l in L[a+1:])


def check_slots(s, counts):
    n = len(s)
    I = range(n)
    K = Counter((i,j) for i,j in combinations(I,2) if s[i] > s[j])
    T = Counter(edge(i,s.index(t)) for i in I for t in I
                if min(i,s[i]) <= t <= max(i,s[i]) and t != s[i])
    actual = K.copy()
    actual.subtract(T)

    def boundary(x):
        R = [i for i in range(x) if s[i] >= x]
        L = sorted((j for j in range(x,n) if s[j] < x),key=s.__getitem__)
        assert len(R) == len(L)
        return R,L

    total = Counter()
    for x in I:
        R,L = boundary(x)
        U,V = boundary(x+1)
        m = len(R)
        p,q = x,s.index(x)
        charge = Counter()
        expected = Counter()
        # Generate the charge and the predicted signed remainder separately.
        if p == q:
            counts["fixed"] += 1
            assert (R,L) == (U,V)
        else:
            if q < x:
                h = R.index(q)
                charge.subtract(edge(q,i) for i in R[h+1:])
                for a in range(h+1,m):
                    via(expected, R[a], L[a], q)
            if s[p] < x:
                k = L.index(p)
                charge.subtract(edge(p,j) for j in L[k+1:])
                for b in range(k+1,m):
                    via(expected, p, U[b-1], L[b])
            if s[p] > x and q > x:
                counts["A"] += 1
                assert (U,V) == (R+[p],L+[q])
                charge.subtract(edge(q,i) for i in R+[p])
                expected[edge(p,q)] -= 1
            elif s[p] > x:
                counts["B"] += 1
                assert (U,V) == ([i for i in R if i!=q]+[p],L)
                charge[edge(p,q)] -= 1
                expected[edge(p,q)] -= 1
            elif q > x:
                counts["C"] += 1
                assert (U,V) == (R,[j for j in L if j!=p]+[q])
                charge.update(edge(p,i) for i in R)
                charge.subtract(edge(q,i) for i in R)
                charge[edge(p,q)] -= 1
                via(expected, p, R[-1], q)
            else:
                counts["D"] += 1
                assert (U,V) == ([i for i in R if i!=q],[j for j in L if j!=p])
                charge.update(edge(p,i) for i in R if i!=q)
        total.update(charge)
        charge.update(potential(U,V))
        charge.subtract(potential(R,L))
        charge.subtract(expected)
        assert not any(charge.values()), (s,x,charge)
    total.subtract(actual)
    assert not any(total.values()), (s,total)


def check_upper(s):
    """Independently count the uses of inversions in the rightward bound."""
    I = range(len(s))
    payer, earlier = set(), set()
    for j in I:
        if j >= s[j]:
            continue
        U = sorted((i for i in I if i<j<=s[i]),key=s.__getitem__,reverse=True)
        V = sorted((k for k in I if s[k]<j<=k),key=s.__getitem__)
        assert len(U) == len(V)
        for slot in range(j,s[j]):
            i = s.index(slot)
            if j < i:
                k = i
            else:
                k = V[U.index(i)]
                assert i < j < k and s[k] < s[i] < s[j]
                assert (i,k) not in earlier
                earlier.add((i,k))
            assert j < k and s[j] > s[k]
            assert (j,k) not in payer
            payer.add((j,k))


if __name__ == "__main__":
    counts = Counter()
    for n in range(1,8):
        for s in permutations(range(n)):
            check_slots(s,counts)
            check_upper(s)
            check_upper(tuple(n-1-t for t in s[::-1]))
    print(sum(factorial(n) for n in range(1,8)), "permutations, both directions checked")
    print(sum(counts.values()), "slot identities verified", dict(counts))
