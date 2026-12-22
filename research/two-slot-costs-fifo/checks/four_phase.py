"""Independent checks for the two four-phase tables. Standard library only."""
from fractions import Fraction
from pathlib import Path
import json

DATA = Path(__file__).resolve().parents[1] / "audit-opus"


def need(ok, *context):
    if not ok:
        raise ValueError(context)


def units(value, scale):
    n = Fraction(value) * scale
    need(n.denominator == 1 and n >= 0, value, scale)
    return int(n)


def lower(records):
    # Use fiftieths at w = 3, 18/5. Start at a destination and undo service.
    rows = []
    need(len(records) == 190, "row count")
    for entries, left, right in records:
        need(all(type(j) is int and 0 <= j < len(records) for j in (left, right)), "link")
        costs = {}
        for x, y, a, b in entries:
            need(all(type(t) is int and 0 <= t <= 2 for t in (x, y)), "label")
            need(x != y and (x, y) not in costs, "pair")
            costs[x, y] = units(a, 50), units(b, 50)
        need(costs, "empty")
        rows.append(costs)

    count = 0
    for i, (_, *links) in enumerate(records):
        for slot, j in enumerate(links):
            for pair, (u, v) in rows[j].items():
                # The incoming page now has online label 'slot'. Offline must hold it.
                need(slot in pair, "missing page after service", i, slot, pair)
                pos = pair.index(slot)
                other = pair[1-pos]
                untouched = slot if other == 2 else other
                # Hit: the old label was 2. Miss: the old page was the sole
                # remaining page. Undo the move in the only possible slot.
                candidates = []
                for old in (2, 1-untouched):
                    prior = (old, untouched) if pos == 0 else (untouched, old)
                    if prior not in rows[i]:
                        continue
                    a, b = rows[i][prior]
                    # 50*r*b for a hit, cheap move or expensive move.
                    p, q = (0, 0) if old == 2 else ((150, 165), (450, 594))[pos]
                    candidates.append((a + (50, 150)[slot] - p - u,
                                       b + (50, 180)[slot] - q - v))
                need(any(min(c) >= 0 for c in candidates), "no common witness", i, slot, pair)
                count += 1
    need(count == 1188, count)
    return count, Fraction(max(max(x) for x in rows[0].values()), 50)


def step(state, page):
    phase, cheap, expensive, last = state
    if page in (cheap, expensive):
        return state, 0
    if page == last and phase == 0:
        return (1, cheap, page, expensive), 2
    phase = 2 if phase == 0 else (phase + 1) % 4
    return (phase, page, expensive, cheap), 1


def patterns(prefix=(0, 1, 2)):
    # Restricted growth strings enumerate equality patterns once each.
    if len(prefix) == 6:
        yield prefix[3:]
        return
    for z in range(max(prefix) + 2):
        if len(prefix) != 4 or z != prefix[3]:
            yield from patterns(prefix + (z,))


def upper(records):
    table = {}
    for s, x, y, a, b in records:
        need(all(type(t) is int and 0 <= t <= 3 for t in (s, x, y)), "label")
        need((x != y or x == 3) and (s, x, y) not in table, "state")
        c, d = units(a, 2), units(b, 2)
        need(c <= 20 and d <= 4, "initial bound")
        table[s, x, y] = c, d
    need(len(table) == 52, "incomplete table")

    def potential(state, pair):
        names = dict(zip(state[1:], range(3)))
        need(len(names) == 3, "memory invariant")
        return table[state[0], names.get(pair[0], 3), names.get(pair[1], 3)]

    count = 0
    for x, y, page in patterns():
        for phase in range(4):
            before = phase, 0, 1, 2
            after, action = step(before, page)
            a, b = potential(before, (x, y))
            # Twice the coefficients in e = w-3. The offline cost is scaled by r.
            c, d = ((0, 0), (2, 0), (6, 2))[action]
            services = [((x, y), 0, 0)] if page in (x, y) else [
                ((page, y), 6, 1), ((x, page), 18, 9)]
            for pair, p, q in services:
                u, v = potential(after, pair)
                need(a + p >= c + u and b + q >= d + v, before, x, y, page, pair)
                count += 1
    need(count == 376, count)
    return count


def cycle():
    state = (0, 'A', 'B', None)
    for page in 'CAC':
        state, move = step(state, page)
        need(move == 1, "prefix")
    start = state
    need(start == (0, 'C', 'B', 'A'), start)
    cheap = 'C'  # Offline keeps A in the expensive slot.
    misses = []
    for i, page in enumerate('ABCBCABABCAC', 1):
        need(page == state[3], i)
        state, move = step(state, page)
        need(move == (2 if i % 4 == 1 else 1), i)
        if page not in (cheap, 'A'):
            cheap = page
            misses.append(i)
    need(state == start and cheap == 'C' and misses == [2, 3, 4, 5, 7, 10], misses)


if __name__ == "__main__":
    lo = json.loads((DATA / "ext_lower_18_5.json").read_text())
    hi = json.loads((DATA / "ext_upper.json").read_text())
    n, bound = lower(lo)
    need(bound == Fraction(577, 50), bound)
    print(f"Lower: {len(lo)} rows, {n} common witnesses, initial bound {bound}")
    print(f"Upper: {len(hi)} states, {upper(hi)} comparisons up to renaming")
    cycle()
    print("Cycle: 9 cheap and 3 expensive moves against 6 cheap moves")
    for test, data in ((lower, lo), (upper, hi)):
        for k in (-1, -2):
            damaged = json.loads(json.dumps(data))
            entry = damaged[1][0][0] if test is lower else damaged[1]
            entry[k] = "0" if test is upper else "500"
            try:
                test(damaged)
            except ValueError:
                continue
            raise RuntimeError("accepted altered potential")
    print("Four altered potentials rejected")
