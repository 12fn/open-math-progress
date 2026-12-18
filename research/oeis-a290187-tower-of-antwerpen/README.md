# OEIS A290187: three-colour Tower of Hanoi with 3n discs (the Tower of Antwerpen)

**Status: rediscovery,** with a correction to OEIS. The optimum is already known (Minsker 1991; Hinz–Klavžar–Milutinović–Petr 2013, Theorem 6.2). What is new here is only that the OEIS data are wrong, plus an independent proof.

## Source

- [OEIS A290187](https://oeis.org/A290187) (Zinser, 2017), "Minimum number of moves …": 5, 23, 68, 168, 377, 801, 1657, … Its attached note says the numbers come from a heuristic ("hoping this was the best"). Only a(1) is minimal.
- **Prior solution:** the puzzle is the Tower of Antwerpen (D. Wood, J. Recreational Math. 14 (1981–82) 17–24), solved by S. Minsker, *The towers of Antwerpen problem*, Inform. Process. Lett. 38 (1991) 107–111. Hinz, Klavžar, Milutinović, Petr, *The Tower of Hanoi – Myths and Maths* (Birkhäuser 2013), §6.2, Theorem 6.2: optimum 3·2^(n+2) − 8n − 10 for n ≥ 2, five moves for n = 1, 30 optimal solutions for n = 2. Minsker's paper itself was not read; the statement is confirmed from the book only.

## Result

True minimum: **5, 22, 62, 150, 334, 710, 1470, 2998, 6062, 12198, 24478, 49046**, i.e. a(1) = 5 and a(n) = 12·2^n − 8n − 10 for n ≥ 2. The OEIS terms fit 27·2^(n−1) − 8n − 15 for n ≥ 5 (an observation on 8 terms).

## Verification

- Upper bound, all n ≥ 1: explicit recursive solution with a complete hand proof (`proof.md` §2), replayed for n ≤ 14 (`scripts/construct.py`).
- Lower bound, all n ≥ 2: **computer-assisted.** Decomposition at the moves of the largest triple gives a monotone min-plus recursion on a 23 × 23 table of set-to-set distances (hand-proved Lemma A); the recursion is bounded below by closed forms through 468,563 inequalities checked symbolically for all m ≥ 4, with base cases m ≤ 3 by direct computation (`scripts/certify.py 3`, about 4 s). The lower bound depends on `certify.py` being correct; it is not formalised and not independently re-implemented.
- Exhaustive BFS over all 60^n positions for n ≤ 5 (`scripts/bfs.c`); n = 6 = 710 from an earlier independent BFS (not rerun). Number of optimal solutions 3, 30, 12 for n = 1, 2, 3 (`count_opt.py`), matching the book's 3 and 30.
- `proof.md` has not had a second reader.

## What remains

Proposing the OEIS correction (new data, formula, references to Wood / Minsker / HKMP) needs a person's decision and, ideally, a read of Minsker's paper. Optional: formalise Lemma A and the certificate.

## Files

- `model.md` (rules, model, checks, OEIS-vs-true table), `lit.md` (literature), `proof.md` (full proof and reproduction commands).
- `scripts/`: `model.py`, `bfs.c`, `mktypes.py`, `phi.py`, `certify.py`, `check_forms.py`, `construct.py`, `oeis_check.py`, `count_opt.py`, `classes.py`, `paths.py`.
- `data/`: BFS tables `F1_n.txt` (n ≤ 5), `forms.txt`, `classes.txt`, `certificate.txt`, `construct.txt`, `oeis_check.txt`, `count_opt.txt`.
