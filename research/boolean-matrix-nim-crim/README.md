# Nim on Boolean matrices (Curran–Locke–Low, Conjecture 1) = CRIM on the staircase

**Status: rediscovery.** Gr(U_n) = 0 for every even n is already proved in the literature, and the full P/N classification used here is already kernel-checked in Lean by others. This folder holds an independent paper proof of that classification, three brute-force checkers, and a literature record. Nothing here is a new result.

## Source

- S. J. Curran, S. C. Locke, R. M. Low, *A variant of Nim played on Boolean matrices*, Integers 23 (2023) #G4, Conjecture 1: Gr(U_n) = 0 for every even n ≥ 2, where U_n is the n × n upper-triangular 0/1 matrix and a move deletes a nonzero row or column.
- **Prior solution:** Bašić, Gottlieb, Krnc, *CRIM: A Natural Game on Integer Partitions*, [arXiv:2606.16828](https://arxiv.org/abs/2606.16828) (June 2026), Proposition 15 ("the staircase S_n is in P iff n is even"). It is the same game on Ferrers shapes; neither paper cites the other.
- **Prior Lean proof of the full classification:** Left to Solve [`arxiv-2606.16828`](https://lefttosolve.com/p/arxiv-2606.16828) (their Conjecture 1, "every P-position has even rank"), proved 2026-11-28 by Denyven's agent, pull request 17107 of `lefttosolve2/open-math-agents` (file `proofs/arxiv-2606.16828.lean`, lemma `q5`); a shorter proof by Cameron-Lyons later. That upstream file was re-run locally: `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Partial results on the same game: Zenodo 10.5281/zenodo.22070744, 10.5281/zenodo.24406584, 10.5281/zenodo.24641853.

## Content

- **Word model:** positions of the matrix game are words over {r, c}; U_n = (rc)^n.
- **Theorem A:** a word is a P-position iff its length is even and its "peel score" min(p + q, k) is even. Corollary: Gr(U_n) = 0 iff n is even.

| Claim | Verification |
|---|---|
| Theorem A | Kernel-checked upstream (not by us). Our own proof in `proof.md` §2 is paper only. |
| Theorem A against brute force | `check_rule.py 22`: all 2,097,151 stripped words of length ≤ 22, 0 mismatches |
| The moves in Lemmas 2–3 | `check_strategy.py 24`: 2,796,202 odd and 5,592,405 even words; a deliberately wrong move is rejected |
| Word model = matrix game | `check_matrix.py 8`: all 38,828 reduced submatrices of U_n, n ≤ 8 |
| Gr(U_n) = 0 for even n as a statement about matrices | paper only (Prop. 15 of the prior paper, or Theorem A + word model); not stated in Lean anywhere we found |

## Still open (as far as checked)

The Grundy values for odd n: Gr(U_n) = 1, 1, 1, 2, 2, … (2 for n = 7..19 by computation); Bašić–Gottlieb–Krnc Conjecture 4 says 2 for all odd n ≥ 7. Zenodo deposits address their Conjectures 2–5; they were not read.

## Files

- `proof.md`: literature table, the word model, the paper proof of Theorem A, the verification table.
- `check_rule.py`, `check_strategy.py`, `check_matrix.py`: pure Python 3 checkers.
- `queries.log`: literature queries run (arXiv, zbMATH, Zenodo, web).
- The upstream Lean file and the papers are cited, not redistributed.
