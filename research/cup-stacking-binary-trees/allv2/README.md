# allv2: cup stacking on complete binary trees, targets other than the root

State: 2026-12-18. Continues `../proof.md` (root solvable for every h >= 3; all vertices for h = 4, 5, 6).

## Status

**The conjecture (every vertex of T_h solvable for all h >= 4) is NOT proved.** What is here:

* **Theorem D.** Every vertex of T_h is a solvable target for every 4 <= h <= 14.
  (Proved by explicit replay of a full move list for every depth; lists for T_7..T_12 are stored in `explicit/`.)
* **Theorem C.** For every h >= 4, every vertex of depth <= 14 of T_h is a solvable target.
* **Theorem R.** A reduction of the conjecture to an "export" statement X(m, c), which for each fixed c is a finite
  problem. Open part: c comparable to m, i.e. deep targets, in particular leaves (proof.md, Section 6).

Full statements and proofs: `proof.md`.

Kinds of evidence, kept apart:

| Claim | Paper proof | Computer-checked (outside Lean) | Lean |
|---|---|---|---|
| Lemmas 0-4, S (transport, descent, shaving, splitting, tall trees) | proof.md Sections 1-2, a few lines each | every rule exercised by explicit replays on T_4..T_16 | none |
| Theorem D (h <= 14) | none needed | explicit move list for every (h, t), replayed by `check.py explicit` | none |
| Theorem C, h <= 2020 - 14 | Lemmas 1-3, S, and Lemma M of ../proof.md | `check.py` | none |
| Theorem C, larger h | additionally Theorem A and Corollary 7.3 of ../proof.md (Step Theorem; audited once, unrefereed) | their finite hypotheses by ../checker.py | none |

Nothing is formalised in Lean. Nothing was submitted or posted anywhere.

## Method in three lines

1. To bring everything to a target r of depth t: solve the subtree of an ancestor of r (smaller tree, same kind of
   problem), then *export* each subtree hanging off the path above, with the path vertices as a "tail", to r (Lemma 1).
2. Exporting T_m to a vertex at distance c from its root means turning T_m into stacks of size c + depth. The bottom
   4 layers can be shaved by the level-game states of ../proof.md of weight m + c whenever such a state exists at a
   level <= m (Lemma 2); a tree with tail can be cut into its halves (Lemma 3).
3. For bounded c everything bottoms out in small explicit cases; for c near 3m and beyond it does not (Section 6).

## Reproduce

    python3 check.py                 # all certificates, all tables, theorem ranges (about 1 s)
    python3 check.py explicit 16     # additionally: every chain for T_4..T_16 expanded to explicit moves and replayed (about 6 s)
    python3 mutate.py                # mutation test of check.py (1431 corruptions, all rejected)

`check.py` is plain Python 3 (standard library only, exact integers), about 470 lines. It does not import the search
code and does not import `../checker.py`; it re-verifies the certificates of the parent directory that it uses
(`../certs/`, `../certs_state/`, `../mixc/`, `../certs_allv/`) with its own code.

Expected last lines of `python3 check.py`:

    verified: 24 explicit target solutions, 331 explicit export certificates, 310 shave certificates, 2009 mix certificates
    [K8] for every 76 <= v <= 2020 there is a verified K=3 state of weight v at a level Lam with 4 Lam <= v + 16
    ALL VERTICES: every vertex of T_h is a solvable target for every h with 4 <= h <= 14
       first height not completely covered: T_15, missing depths [15]
    EXPORT: the export hypothesis G(m, c) of Lemma 1 is established for all mG(c) <= m <= 2020 - c, where
       mG(2)=0, mG(3)=2, mG(4)=1, mG(5)=3, mG(6)=2, mG(7)=2, mG(8)=3, mG(9)=4, mG(10)=4, mG(11)=6, mG(12)=4, mG(13)=3, mG(14)=11, mG(15)=12, mG(17)=19
    BOUNDED DEPTH: finite hypotheses of Theorem C verified with D = 14 (and HB = 12):
       => every vertex of depth <= 14 of T_h is a solvable target for every h >= 4

## Files

* `proof.md` - statements, proofs, list of finite computations, what is open.
* `check.py` - the checker (trusted part). `mutate.py` - mutation test.
* `zc/`, `xc/` - explicit move lists for export problems Z(m, l, c) (`xc/` are the cases l = 1). Files `*.inf`, `*.unk`
  are search bookkeeping ("solver said infeasible" / "solver timed out"); they are not certificates and are not read
  by `check.py`.
* `sc/` - new band (shave) certificates of small weight at low level.
* `explicit/` - explicit solutions for every depth of T_7, ..., T_12.
* Search code, untrusted, not needed to check anything: `xs.py`, `zs.py`, `blanket.py`, `auto.py`, `wish.py` (CP-SAT
  searches for export certificates), `gen.py`, `minlev.py`, `tgt.py` (integer program for band certificates),
  `sweep.py` (integer program for band certificates), `need.py`, `need1.py` (which missing small cases would help),
  `tower.py` (an experiment that was not needed), `build_explicit.py`, `showx.py`; `logs/`.
  `fill.py` regenerates `proof.md` and `README.md` from `tmpl/` with the numbers printed by `check.py`. They need the OR-tools
  venv `../(not included) and `../blocks*.pkl`.

## Gaps and caveats

* Deep targets are open: depth > 14 in T_h for h > 14. The first missing cases are listed by `python3 check.py`.
* The paper lemmas here are short, but were written and checked by one AI agent in one session and have not been
  read by anyone else. The explicit
  replays (h <= 16) test the composition rules, not the tall-tree part (Lemma 4, Corollary 7.3).
* For h > 2020 - 14 Theorem C inherits the status of `../proof.md` (Step Theorem: audited once, unrefereed).
* "Infeasible" outputs of CP-SAT were used only to steer the search.
* No literature search was done for this continuation beyond `../audit-opus/REPORT.md` (which found no proof of the
  conjecture or of the root case as of 2026-12-18).
