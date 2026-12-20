# OEIS A290187: three-colour Tower of Hanoi with 3n discs (the Tower of Antwerpen)

**Status: rediscovery with an OEIS discrepancy.** We give an independent proof of the known optimum and identify the incorrect minima in A290187. Priority for pointing out the error is unclear.

**Prior work (audited 19 December 2026).** [Minsker (1991)](https://doi.org/10.1016/0020-0190%2891%2990230-F) claims an optimal algorithm. [Lunnon’s Towers of Antwerp](https://brandone.github.io/hanoi/java/#Towers%20of%20Antwerp) allows equal sizes to touch and gives the recurrences and exact minimum, 5 for n = 1 and 12·2ⁿ−8n−10 thereafter. Relabelling colours gives the same rotation. The audit located [Hinz–Klavžar–Milutinović–Petr (2013), §6.2](https://doi.org/10.1007/978-3-0348-0237-6_7) but could not verify the theorem number or wording.

[Zinser’s note](https://oeis.org/A290187/a290187.txt) describes a heuristic. [A290187 (2017)](https://oeis.org/A290187) lists 5, 23, 68, 168, … as minima instead of 5, 22, 62, 150, … for the same indices. All eleven displayed terms for n = 2 through 12 disagree. The audit found no earlier independent correction explicitly naming A290187 and no general proof of the empirical fit below.

## Source

- [OEIS A290187](https://oeis.org/A290187) (Zinser, 2017), "Minimum number of moves …": 5, 23, 68, 168, 377, 801, 1657, … Its attached note says the numbers come from a heuristic ("hoping this was the best"). Only a(1) is minimal among the displayed terms.
- D. Wood introduced the Tower of Antwerpen in J. Recreational Math. 14 (1981–82) 17–24.

## Result

True minimum: **5, 22, 62, 150, 334, 710, 1470, 2998, 6062, 12198, 24478, 49046**, i.e. a(1) = 5 and a(n) = 12·2^n − 8n − 10 for n ≥ 2. The OEIS terms fit 27·2^(n−1) − 8n − 15 for n ≥ 5 (an observation on 8 terms).

## Verification

- Upper bound, all n ≥ 1: explicit recursive solution with a complete hand proof (`proof.md` §2), replayed for n ≤ 14 (`scripts/construct.py`).
- Lower bound, all n ≥ 2: **computer-assisted.** Decomposition at the moves of the largest triple gives a monotone min-plus recursion on a 23 × 23 table of set-to-set distances (hand-proved Lemma A); the recursion is bounded below by closed forms through 468,563 inequalities checked symbolically for all m ≥ 4, with base cases m ≤ 3 by direct computation (`scripts/certify.py 3`, about 4 s). The lower bound depends on `certify.py` being correct; it is not formalised and not independently re-implemented.
- Exhaustive BFS over all 60^n positions for n ≤ 5 (`scripts/bfs.c`); n = 6 = 710 from an earlier independent BFS (not rerun). Number of optimal solutions 3, 30, 12 for n = 1, 2, 3 (`count_opt.py`).
- `proof.md` has not had a second reader.

## What remains

Proposing the OEIS correction (new data, formula, references to Wood / Minsker / HKMP) needs a person's decision and, ideally, a read of Minsker's paper. Optional: formalise Lemma A and the certificate.

## Files

- `model.md` (rules, model, checks, OEIS-vs-true table), `lit.md` (literature), `proof.md` (full proof and reproduction commands).
- `scripts/`: `model.py`, `bfs.c`, `mktypes.py`, `phi.py`, `certify.py`, `check_forms.py`, `construct.py`, `oeis_check.py`, `count_opt.py`, `classes.py`, `paths.py`.
- `data/`: BFS tables `F1_n.txt` (n ≤ 5), `forms.txt`, `classes.txt`, `certificate.txt`, `construct.txt`, `oeis_check.txt`, `count_opt.txt`.
