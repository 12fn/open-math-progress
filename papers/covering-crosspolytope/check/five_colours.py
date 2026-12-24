"""Is there a proper 5-colouring of H_d for d = 3, 4, 5? This question belongs to 2d + 5 copies (Section 5 of the paper).
It writes a formula and calls a SAT solver, so it is not a part of run.sh. The answer rests on the solver: no certificate is checked.
Usage: SOLVER=/path/to/cadical python3 five_colours.py      (any solver with exit code 10 for "yes" and 20 for "no" will do)
Standard library only, apart from the solver."""
import os
import subprocess
import tempfile
from itertools import combinations, product


def graph(d):
    """vertices (signs, j) as points times 2d - 1; edges for taxi distance at least 2(2d - 3)"""
    V = [tuple((1 if i == j else 2) * s for i, s in enumerate(e)) for e in product((1, -1), repeat=d) for j in range(d)]
    return V, [(a, b) for a, b in combinations(range(len(V)), 2) if sum(abs(x - y) for x, y in zip(V[a], V[b])) >= 2 * (2 * d - 3)]


def ask(d, k):
    V, E = graph(d)
    clauses = [[k * v + c + 1 for c in range(k)] for v in range(len(V))]
    clauses += [[-(k * a + c + 1), -(k * b + c + 1)] for a, b in E for c in range(k)]
    near, clique = set(E), []            # different colours for the vertices of one clique
    for v in range(len(V)):
        if len(clique) < k and all((u, v) in near for u in clique):
            clauses.append([k * v + len(clique) + 1])
            clique.append(v)
    with tempfile.NamedTemporaryFile("w", suffix=".cnf") as f:
        f.write(f"p cnf {k * len(V)} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
        f.flush()
        code = subprocess.run([os.environ["SOLVER"], f.name], stdout=subprocess.DEVNULL).returncode
    print(f"H_{d}: {len(V)} vertices, {len(E)} edges, {k} colours:", {10: "a colouring exists", 20: "no colouring"}.get(code, f"no answer, exit code {code}"), flush=True)


for d, k in ((3, 4), (3, 5), (3, 6), (4, 4), (4, 5), (4, 6), (5, 4), (5, 5)):
    ask(d, k)
