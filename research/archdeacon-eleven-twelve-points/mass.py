#!/usr/bin/env python3
"""Count *all* allowable two-parent gluings by brute force in Python.
Checks completeness by orbit weights, without sorting or storing children.
Uses no deletion-rank test, loss bounds, or C++ data other than the tables to test.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import argparse
import json
import os
from time import perf_counter
from checker import ABC, LIMIT, require, rotate, systems, templates


def frames(rows, omit=''):
    """Use maximum rooted images, not the search program's minimum.
    Return the core and ALL ordered lists of old labels realizing that image.
    """
    names = ABC[:len(rows)].replace(omit, '')
    labels = ABC[:len(names)]
    old = {v: rows[ABC.index(v)].replace(omit, '') if omit else rows[ABC.index(v)] for v in names}
    best, maps = (), []
    for direction in (1, -1):
        work = {v: r[::direction] for v, r in old.items()}
        for root, around in work.items():
            for i in range(len(around)):
                tail = around[i:] + around[:i]
                mapping = str.maketrans(root + tail, labels)
                test = rotate(work[tail[0]].translate(mapping))
                if best and test < best[1]:
                    continue
                value = (labels[1:], test, *(rotate(work[ch].translate(mapping)) for ch in tail[1:]))
                if value > best:
                    best = value
                    maps.clear()
                if value == best:
                    maps.append((root + tail, direction))
    return best, maps


def scores(rows):
    """Use the literal definition to accumulate deletion scores in one pass."""
    n = len(rows)
    count = 0
    through = Counter()
    for vertices, want in templates(n):
        choices = set()
        for ch, triple in zip(vertices, want):
            s = rows[ABC.index(ch)]
            a, b, c = map(s.index, triple)
            choices.add((b-a) % (n-1) < (c-a) % (n-1))
        if len(choices) > 1:
            count += 1
            through.update(vertices)
    return count, {v: count-through[v] for v in ABC[:n]}


def weight_table(n, prefix):
    result = Counter()
    for r in systems(f'{prefix}{n}.txt', n):
        score, deletions = scores(r)
        degree = sum(w <= LIMIT[n-1] for w in deletions.values())
        require(degree >= 2, ('unreachable', r))
        _, autos = frames(r)
        result[score] += Fraction(degree*(degree-1), len(autos))
    return result


def collect(n, prefix):
    k = n-2
    groups = defaultdict(set)
    info = {}
    for r in systems(f'{prefix}{n-1}.txt', n-1):
        bad, deletions = scores(r)
        for v, common in deletions.items():
            base, images = frames(r, v)
            require(info.setdefault(base, (common, len(images))) == (common, len(images)),
                    'inconsistent core')
            for order, sense in images:
                mapping = str.maketrans(order+v, ABC[:k]+'*')
                side = tuple(rotate(r[ABC.index(ch)][::sense].translate(mapping).replace('*', 'Z'))
                             for ch in order+v)
                groups[base].add((bad, side))
    return [(base, *info[base], sorted(sides)) for base, sides in groups.items()]


def encode_side(k, base, item, pairs):
    cost, rows = item
    # Distance from each possible start symbol to Z in that very row.
    gaps = tuple(r.index('Z') for r in rows[:k])
    require(tuple(r.replace('Z','') for r in rows[:k]) == base, 'wrong projection')
    distance = {ch: {v: (r.index('Z')-r.index(v)) % k for v in r if v != 'Z'}
                for ch, r in zip(ABC[:k], rows)}
    across = [(distance[i][j], distance[j][i]) for i, j in pairs]
    # Enumerate all k choices at a tip. The other tip is Z.
    ring = rows[k]
    choices = [ring[:i]+'Z'+ring[i:] for i in range(k)]
    def positive(r, i, j):
        return rotate(''.join(ch for ch in r if ch in (i, j, 'Z'))) == i+j+'Z'
    # Each integer has k*k bytes. One byte for each ordered pair of tip choices.
    left, right = [], []
    for i, j in pairs:
        signs = [positive(r, i, j) for r in choices]
        left.append(int.from_bytes(bytes(t for t in signs for _ in choices), 'little'))
        right.append(int.from_bytes(bytes(signs)*k, 'little'))
    return cost, gaps, across, left, right


@lru_cache(None)
def copies(k, t):
    # One block of k*k bytes per ordering of the t tied insertions.
    width = k*k
    single = int.from_bytes(b'\1'*width, 'little')
    stride = 1 << (8*width)
    total = (stride**(1 << t)-1)//(stride-1)
    # Start with constant false and true, then one variable per tie.
    masks = [0, total]
    for bit in range(t):
        masks.append(sum(stride**i for i in range(1 << t) if i & (1 << bit)))
    table = [[(a & (total-b), b & (total-a)) for b in masks] for a in masks]
    return single, single*total, table


def brute_group(group):
    base, common, aut, sides = group
    k = len(base)
    pairs = list(combinations(ABC[:k], 2))
    edges = [(ABC.index(i), ABC.index(j)) for i,j in pairs]
    rows = [encode_side(k, base, item, pairs) for item in sides]
    cap = LIMIT[k+2]
    hist = Counter()
    tested = 0
    for x, (ca, ga, da, left, _) in enumerate(rows):
        for y in range(x, len(rows)):
            cb, gb, db, _, right = rows[y]
            multiplicity = 1 if x == y else 2
            indices = [0]*k
            t = 0
            for i in range(k):
                if ga[i] == gb[i]:
                    indices[i] = t+2
                    t += 1
            single, units, table = copies(k, t)
            tested += multiplicity*(1 << t)*k*k
            # Count planar cross quadruples in every completion, simultaneously.
            total = 0
            for h, (i, j) in enumerate(edges):
                ai, aj = da[h]
                bi, bj = db[h]
                u = indices[i] or (ai < bi)
                v = indices[j] or (aj < bj)
                positive, negative = table[u][v]
                if positive:
                    total += positive * (left[h] & (single-right[h]))
                if negative:
                    total += negative * (right[h] & (single-left[h]))
            # Individual byte values never exceed C(k,2). A high bit after
            # adding 128-needed identifies exactly those at or above needed.
            origin = ca+cb-common+len(pairs)
            needed = origin-cap
            if (total + (128-needed)*units) & (128*units):
                size = (1 << t)*k*k
                for count, freq in Counter(total.to_bytes(size, 'little')).items():
                    if count >= needed:
                        hist[origin-count] += multiplicity*freq
    return tested, {s: Fraction(v, aut) for s,v in hist.items()}


def compute(groups):
    result = Counter()
    trials = 0
    for group in groups:
        count, add = brute_group(group)
        trials += count
        result.update(add)
    return trials, result


def distribute(groups, jobs):
    # Workers are forked after building the read-only groups. Small summaries
    # fit in pipes. The calling process also computes a share.
    bins = [[] for _ in range(jobs)]
    load = [0]*jobs
    for g in sorted(groups, key=lambda g: -len(g[-1])):
        i = load.index(min(load))
        bins[i].append(g)
        load[i] += len(g[-1])**2
    children = []
    for group_list in bins[1:]:
        receiver, sender = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(receiver)
            count, value = compute(group_list)
            with os.fdopen(sender, 'w') as out:
                json.dump([count, {k: str(v) for k,v in value.items()}], out)
            os._exit(0)
        os.close(sender)
        children.append((pid, receiver))
    trials, answer = compute(bins[0])
    for pid, receiver in children:
        with os.fdopen(receiver) as stream:
            data = stream.read()
        require(os.waitpid(pid, 0)[1] == 0, 'worker failed')
        count, value = json.loads(data)
        trials += count
        answer.update({int(k): Fraction(v) for k, v in value.items()})
    return trials, answer


def run(n, prefix, jobs):
    start = perf_counter()
    groups = collect(n, prefix)
    print('order', n, 'cores', len(groups), 'sides', sum(len(g[-1]) for g in groups), flush=True)
    trials, got = distribute(groups, jobs)
    print('ordered labelled completions', trials, 'seconds', round(perf_counter()-start, 3), flush=True)
    want = weight_table(n, prefix)
    print('weighted join counts', {k:str(got[k]) for k in sorted(got)})
    print('weighted output counts', {k:str(want[k]) for k in sorted(want)})
    require(got == want, 'orbit mass discrepancy')
    print('PASS', n, 'total seconds', round(perf_counter()-start, 3), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('orders', type=int, nargs='+', choices=range(5,11))
    p.add_argument('--jobs', type=int, default=6, choices=range(1,8))
    p.add_argument('--prefix', default='data/n')
    opts = p.parse_args()
    for n in opts.orders:
        run(n, opts.prefix, opts.jobs)
