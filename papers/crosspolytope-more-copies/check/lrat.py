"""A small checker for LRAT certificates. Every new clause must follow by unit propagation along the listed clauses; other steps are refused.
The last clause must be empty. Usage: python3 lrat.py formula.cnf certificate.lrat (or .lrat.xz)"""
import lzma
import sys


class Wrong(Exception):
    pass


def parse(text):
    """the clauses of a DIMACS file"""
    lines = [l.split() for l in text.splitlines() if l and l[0] != "c"]
    head, body = lines[0], [tuple(map(int, l)) for l in lines[1:]]
    if head[:2] != ["p", "cnf"] or len(body) != int(head[3]) or any(c[-1] != 0 or 0 in c[:-1] for c in body) or any(abs(x) > int(head[2]) for c in body for x in c):
        raise Wrong("not a proper formula")
    return int(head[2]), [c[:-1] for c in body]


def verify(clauses, lines):
    """the number of steps up to the empty clause; raises Wrong"""
    known = {i: frozenset(c) for i, c in enumerate(clauses, 1)}
    steps = 0
    for line in lines:
        words = line.split()
        if words[1] == "d":
            continue                                            # deletions only save memory
        name, *rest = map(int, words)
        cut = rest.index(0)
        clause, hints = frozenset(rest[:cut]), rest[cut + 1:]
        if name in known or hints.pop() != 0 or 0 in hints:
            raise Wrong(f"step {name}: bad form")
        false = set(clause)                                     # suppose that all literals of the clause are false
        for h in hints:
            if h not in known:
                raise Wrong(f"step {name}: clause {h} is not known")
            left = known[h] - false
            if not left:
                break
            if len(left) > 1:
                raise Wrong(f"step {name}: clause {h} is not a unit clause")
            false.add(-next(iter(left)))
        else:
            raise Wrong(f"step {name}: no contradiction")
        known[name] = clause
        steps += 1
        if not clause:
            return steps
    raise Wrong("no empty clause")


def read(path):
    with (lzma.open(path, "rt") if path.endswith(".xz") else open(path)) as f:
        yield from f


if __name__ == "__main__":
    print("VERIFIED,", verify(parse(open(sys.argv[1]).read())[1], read(sys.argv[2])), "steps")
