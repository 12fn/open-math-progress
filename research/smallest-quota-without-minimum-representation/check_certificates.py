#!/usr/bin/env python3
"""Check the certificates for the quotas 2 to 12. Only whole numbers, only the standard library.

What is checked, and why it is enough, is in PROOF.md, section 6. The words used here:

  counts   for each weight v = 1, ..., q-1 the number of players with this weight
  box      lower limits lo[v] and upper limits hi[v] for the counts (hi[v] may be infinite)
  tree     starts with the box of all counts and cuts boxes in two until each piece is settled
  leaf     'n'  no group in the box reaches the quota
           'ok' a table v -> L[v]. It is a representation of every game in the box,
                and each L[v] is a lower bound that has its own certificate
           'x'  left open

File format (JSON): q, certs, tree. The tree is written in the order "piece with more players first".
  certificate = [M, v, r, D, types, Y, Z]
     M      list of [weight, number]: players that are needed
     claim  every player of weight v has weight at least r in every integer representation
     types  [v, u1, u2, ...]: the first entry is ONE player of weight v, the others are all other players in M
     Y, Z   lists of [multiplier, group]: winning and losing groups, given by numbers per entry of types
"""
import gzip
import json
import os
import sys

INF = 10**9


class Bad(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Bad(message)


def no_float(text):
    raise Bad("a number that is not whole: " + text)


def check_certificate(q, cert):
    """Return (M, v, r) if the certificate proves the bound r, else raise Bad."""
    M, v, r, D, types, Y, Z = cert
    need(len({u for u, _ in M}) == len(M), "a weight is listed twice in M")
    M = dict(M)
    need(all(1 <= u < q and k >= 1 for u, k in M.items()), "bad player list")
    need(v in M and types[0] == v and D >= 1, "bad head of a certificate")
    others = types[1:]
    need(len(set(others)) == len(others) and all(u in M for u in others), "bad list of types")
    number = [1] + [M[u] - (1 if u == v else 0) for u in others]
    total = [0] * len(types)
    for sign, groups in ((1, Y), (-1, Z)):
        for multiplier, group in groups:
            need(multiplier >= 1 and len(group) == len(types), "bad multiplier or group")
            need(all(0 <= k <= n for k, n in zip(group, number)), "a group uses players that are not there")
            weight = sum(k * u for k, u in zip(group, types))
            if sign == 1:
                need(weight >= q, "a group that should win loses")
            else:
                need(weight < q, "a group that should lose wins")
            for i, k in enumerate(group):
                total[i] += sign * multiplier * k
    sum_win = sum(m for m, _ in Y)
    sum_lose = sum(m for m, _ in Z)
    need(total[0] <= D and max(total[1:], default=0) <= 0, "the sum of the groups is too large")
    need(sum_win >= sum_lose, "the losing groups have more multipliers than the winning ones")
    need(sum_lose > D * (r - 1), "the multipliers do not give the bound")
    return M, v, r


def represents(q, hi, L):
    """Is v -> L[v] a representation of every game with counts <= hi?

    best_lose[s]: largest L-total of a group of weight s < q.
    best_win[s]:  smallest L-total of a group of weight s, where s = q means "q or more".
    More than q players of one weight are never needed.
    """
    best_lose = [None] * q
    best_win = [None] * (q + 1)
    best_lose[0] = best_win[0] = 0
    for v in range(1, q):
        for _ in range(min(hi[v], q)):
            changed = False
            for s in range(q - 1 - v, -1, -1):
                if best_lose[s] is not None:
                    new = best_lose[s] + L[v]
                    if best_lose[s + v] is None or new > best_lose[s + v]:
                        best_lose[s + v] = new
                        changed = True
            for s in range(q - 1, -1, -1):
                if best_win[s] is not None:
                    t = min(q, s + v)
                    new = best_win[s] + L[v]
                    if best_win[t] is None or new < best_win[t]:
                        best_win[t] = new
                        changed = True
            if not changed:
                break
    return best_win[q] is None or best_win[q] > max(x for x in best_lose if x is not None)


def check_file(q, data):
    need(data["q"] == q, "the file is for another quota")
    weights = range(1, q)
    proved = [check_certificate(q, c) for c in data["certs"]]
    tree = data["tree"]
    settled = losing = position = 0
    open_boxes = []
    stack = [({v: 0 for v in weights}, {v: INF for v in weights})]
    while stack:
        lo, hi = stack.pop()
        need(position < len(tree), "the tree ends too early")
        node = tree[position]
        position += 1
        if node[0] == "s":
            v = node[1]
            need(v in lo and lo[v] < hi[v], "a cut that does not cut")
            stack.append((lo, {**hi, v: lo[v]}))
            stack.append(({**lo, v: lo[v] + 1}, hi))
        elif node[0] == "n":
            need(sum(v * hi[v] for v in weights) < q, "a group in the box reaches the quota")
            losing += 1
        elif node[0] == "ok":
            L = {}
            for v, bound, number in node[1]:
                need(v in lo and v not in L, "bad table in a leaf")
                if number == -1:
                    need(bound == 0, "a bound without a certificate")
                else:
                    need(0 <= number < len(proved), "a certificate is missing")
                    M, u, r = proved[number]
                    need(u == v and 0 <= bound <= r, "a certificate for another bound")
                    need(all(k <= max(lo[w], 1 if w == v else 0) for w, k in M.items()),
                         "a certificate uses players that may be absent")
                L[v] = bound
            for v in weights:
                need(v in L or hi[v] == 0, "a weight without a bound")
                L.setdefault(v, 0)
            need(represents(q, hi, L), "the bounds do not represent the games of the box")
            settled += 1
        elif node[0] == "x":
            open_boxes.append((lo, hi))
        else:
            raise Bad("unknown entry in the tree")
    need(position == len(tree), "the tree is too long")
    return len(proved), settled, losing, open_boxes


def list_for_quota_12():
    """The 54 boxes of the theorem: one 2, one 3, three or more 4s, two or more 6s, one or more 7s, any 8s, 10s, 11s."""
    boxes = set()
    exactly = lambda k: (k, k)
    for sevens in (exactly(1), (2, INF)):
        for eights in (exactly(0), exactly(1), (2, INF)):
            for tens in (exactly(0), exactly(1), (2, INF)):
                for elevens in (exactly(0), exactly(1), (2, INF)):
                    box = {v: exactly(0) for v in range(1, 12)}
                    box.update({2: exactly(1), 3: exactly(1), 4: (3, INF), 6: (2, INF),
                                7: sevens, 8: eights, 10: tens, 11: elevens})
                    boxes.add(tuple(sorted(box.items())))
    return boxes


def main():
    folder = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates")
    print("quota  certificates  boxes settled  boxes that never win  boxes left open")
    for q in range(2, 13):
        name = "quota_%d.json.gz" % q
        try:
            with gzip.open(os.path.join(folder, name), "rt", encoding="ascii") as f:
                data = json.load(f, parse_float=no_float, parse_constant=no_float)
            certificates, settled, losing, open_boxes = check_file(q, data)
            if q <= 11:
                need(not open_boxes, "a box is left open")
            else:
                found = {tuple(sorted((v, (lo[v], hi[v])) for v in lo)) for lo, hi in open_boxes}
                need(len(open_boxes) == 54 and found == list_for_quota_12(),
                     "the open boxes are not the list of the theorem")
        except (Bad, OSError, EOFError, ValueError, TypeError, KeyError, IndexError, AttributeError) as error:
            print("FAILED: %s: %s: %s" % (name, type(error).__name__, error))
            return 1
        print("%5d  %12d  %13d  %20d  %15d" % (q, certificates, settled, losing, len(open_boxes)))
    print("quotas 2 to 11: every game has a minimum representation")
    print("quota 12: the 54 open boxes are exactly the list in the theorem")
    return 0


if __name__ == "__main__":
    sys.exit(main())
