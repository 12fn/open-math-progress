"""The case tree with isl. Second route for ../tree.py.

This program builds the tree itself. It keeps the set S of integer points that are still to be excluded, takes a
sample point, looks for a certificate that covers the point, and subtracts the whole region of the certificate.
If no certificate is found, the node is split and the remaining set is passed on. The variable called g here is the
start of the second run, u in the paper. New defects are called p0, p1, ... by depth.
"""

import itertools

from pinned import isl, need

pairs = list(itertools.combinations(range(5), 2))


def find(d, left, right):
    # A heuristic only. Find one reason per pair to distinguish the blocks.
    # The proof region is built separately, by ban, with free start and width.
    lo = 1 if left else 0
    hi = len(d) - 2 if right else len(d) - 1
    N = d[-1]
    for b in range(N // 5, 2, -1):
        for x in sorted(
            {max(0, d[lo] + 1 - b)}
            | {
                v - t * b + e
                for v in d
                for t in range(6)
                for e in [0, 1]
                if max(0, d[lo] + 1 - b)
                <= v - t * b + e
                <= min(N - 5 * b, d[hi] - 4 * b - 1)
            }
        ):
            if x > min(N - 5 * b, d[hi] - 4 * b - 1):
                continue
            inds = [(v - x) // b if (v - x) % b else -1 for v in d]
            sets = [[h for h in range(1, len(d) - 1) if inds[h] == i] for i in range(5)]
            if sum(map(bool, sets)) < 3:
                continue
            out = []
            for i, j in pairs:
                if not sets[i] and not sets[j]:
                    if x + i * b < d[lo] or x + (j + 1) * b > d[hi]:
                        break
                    a = max(h for h in range(hi) if d[h] <= x + i * b)
                    c = max(h for h in range(hi) if d[h] <= x + j * b)
                    if ((j - i) * b + c - a) % 2 != 1:
                        break
                    out.append((0, i, j, a, c))
                else:
                    found = False
                    for p, q in [(i, j), (j, i)]:
                        for h in sets[p]:
                            y = d[h] + (q - p) * b
                            if d[lo] < y < d[hi] and y not in d:
                                a = max(z for z, v in enumerate(d) if v < y)
                                out.append((1, p, q, h, a))
                                found = True
                                break
                        if found:
                            break
                    if not found:
                        break
            else:
                return b, x, out


def ban(D, w, left, right):
    # Recheck the combinatorial conditions independently of the sample.
    # D holds variable names for the endpoints and known consecutive defects.
    lo = int(left)
    hi = len(D) - 1 - int(right)
    b, x, out = w
    need(sorted(tuple(sorted((i, j))) for _, i, j, _, _ in out) == pairs, "ten pairs")
    terms = ["x>=0", "x+5y<=n", "y>=3", f"y%2={b % 2}"]
    for t, i, j, h, a in out:
        if t:
            need(0 < h < len(D) - 1 and lo <= a < hi, "indices")
            terms.append(f"x+{i}y<{D[h]}<x+{i + 1}y")
            terms.append(f"{D[a]}<{D[h]}+{j - i}y<{D[a + 1]}")
        else:
            need(lo <= h <= a < hi and ((j - i) * b + a - h) % 2 == 1, "parity")
            for r, z in [(i, h), (j, a)]:
                terms.append(f"{D[z]}<=x+{r}y and x+{r + 1}y<={D[z + 1]}")
    return "exists x,y : " + " and ".join(dict.fromkeys(terms))


count = 0


def rec(D, l, r, depth, S):
    # S is the remaining integer set. l,r indicate unexplored ends.
    global count

    def subset(t):
        return isl.Set("{[" + ",".join(D[1:]) + "] : " + t + "}")

    while not S.is_empty():
        p = S.sample_point()
        d = [0] + [
            p.get_coordinate_val(isl.dim_type.set, i).to_python()
            for i in range(len(D) - 1)
        ]
        count += 1

        def expected():
            # The six consecutive defects of the exceptional family.
            for i in range(1, len(d) - 6):
                if (
                    d[-1] % 60 == 34
                    and 1 <= d[i] <= 4
                    and [x - d[i] for x in d[i : i + 6]]
                    == [
                        0,
                        (d[-1] - 7) // 3,
                        (d[-1] - 4) // 3,
                        (2 * d[-1] - 11) // 3,
                        (2 * d[-1] - 8) // 3,
                        d[-1] - 5,
                    ]
                ):
                    A, B, C, E, F, G = D[i : i + 6]
                    return subset(
                        f"n%60=34 and 1<={A}<=4 and 3*({B}-{A})=n-7 and {C}={B}+1 and 3*({E}-{C})=n-7 and {F}={E}+1 and 3*({G}-{F})=n-7"
                    )

        X = expected()
        if X is not None:
            S = S.subtract(X)
            continue
        w = find(d, l, r)
        if w:
            T = subset(ban(D, w, l, r))
            S = S.subtract(T)
            if S.n_basic_set() > 3000:
                S = S.coalesce()
            continue

        if depth >= 10 or not (l or r):
            need(False, "unresolved branch")
        # Split exhaustively on whether the next defect exists.
        onleft = l and (not r or d[1] >= d[-1] - d[-2])
        v = "p" + str(depth)
        if onleft:
            rec(D, False, r, depth + 1, S.intersect(subset(f"3{D[1]}<=n-7")))
            i = 1
        else:
            rec(D, l, False, depth + 1, S.intersect(subset(f"3*(n-{D[-2]})<=n-7")))
            i = len(D) - 1
        D = D.copy()
        D.insert(i, v)
        S = S.insert_dims(isl.dim_type.set, i - 1, 1).set_dim_name(
            isl.dim_type.set, i - 1, v
        )
        z = f"{D[i + 1]}-{v}" if onleft else f"{v}-{D[i - 1]}"
        S = S.intersect(subset(f"{D[i - 1]}<{v}<{D[i + 1]} and 3*({z})<=n-7"))
        # Apply the second five-block test of the paper. For the exact
        # width test require that no earlier distance >=2 is present.
        j = D.index("a") if onleft else D.index("c")
        L = "b-a" if onleft else "c-" + ("g" if "g" in D else "b")
        T = "a" if onleft else "n-c"
        dist = "a-" + v if onleft else v + "-c"
        if onleft and j <= 3 or not onleft and len(D) - 1 - j <= 3:
            S = S.intersect(
                subset(f"{dist}=1 or 4*({T})<{L}+24 or {dist}>={L}-10 or {L}<70")
            )
            gap = 1 if "g" in D else 0
            prev = "1=1"
            if onleft and j == 3:
                prev = f"a-{D[2]}=1"
            if not onleft and len(D) - 1 - j == 3:
                prev = f"{D[-3]}-c=1"
            S = S.subtract(
                subset(
                    f"""exists y,h : {prev} and y%2=1 and 2<={dist} and 1<=h<y and h<{dist}<h+y<={T} and 3y-h<{L} and {L}+{gap}<4y-h and 2*(4y-h-({L})-{gap})<={L} and {dist}!=y and {dist}!=4y-({L})-{gap} and 3y!={L}+{gap}"""
                )
            )
        for t in [f"{z}=1", f"{z}>=2"]:
            rec(D, l, r, depth + 1, S.intersect(subset(t)))
        return


for gap in (1, 0):
    for edge in ("none", "left", "right"):
        D = (
            ["0"]
            + ([] if edge == "left" else ["a"])
            + ["b"]
            + (["g"] if gap else [])
            + ([] if edge == "right" else ["c"])
            + ["n"]
        )
        a = "0" if edge == "left" else "a"
        c = "n" if edge == "right" else "c"
        g = "g" if gap else "b"
        S = isl.Set(
            "{["
            + ",".join(D[1:])
            + "]: n%6=4 and n>=190 and "
            + ("1<=a and " if a == "a" else "")
            + ("c<n and " if c == "c" else "")
            + ("g=b+1 and " if gap else "")
            + f"n-10<=3*(b-{a})<=n-7 and 21*({c}-{g})>=4*(n-7) and 3*({c}-{g})<=n-7"
            + "}"
        )
        rec(D, a == "a", c == "c", 0, S)
        print(f"gap {gap}, end touched: {edge}: nothing left, {count} steps so far", flush=True)
