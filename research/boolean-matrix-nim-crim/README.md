# Nim on Boolean matrices (Curran–Locke–Low, Conjecture 1) = CRIM on the staircase

**Status: rediscovery.** The staircase theorem and the full losing-position criterion were already proved. We give an independent paper proof and three brute-force checkers.

**Prior work (audited 19 December 2026).** Reversing the columns in [Curran–Locke–Low’s upper triangle (2023)](https://math.colgate.edu/~integers/xg4/xg4.pdf) gives the CRIM staircase. [Bašić–Gottlieb–Krnc, Proposition 15](https://arxiv.org/pdf/2606.16828) ([15 June 2026](https://arxiv.org/abs/2606.16828)) proves it loses exactly for even n, settling the matrix conjecture. [Left to Solve](https://lefttosolve.com/p/arxiv-2606.16828) credits Denyven on 28 November 2026 and Cameron-Lyons for a later shortening. [PR 17107](https://github.com/lefttosolve2/open-math-agents/pull/17107) proves both directions of the classification. A boundary word loses exactly when its length and score are both even. See [`losing_classification`](https://github.com/lefttosolve2/open-math-agents/pull/17107.patch) and [`q5`](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2606.16828.lean#L895). We rechecked the upstream Lean proof with only `propext`, `Classical.choice` and `Quot.sound`.

[Josh Roberts](https://zenodo.org/records/25139048) also claimed the classification on 13 December 2026, with restricted files. Earlier bounded cases include [Mehat](https://zenodo.org/records/22070744) through six rows or columns, [PR 26523](https://github.com/the-omega-institute/trureturing/pull/26523) and [Ma–Zhang](https://zenodo.org/records/24406584) for four parts, and [DannyExperiments](https://zenodo.org/records/24641853) for all nimbers through four rows or columns.

## Source

- S. J. Curran, S. C. Locke, R. M. Low, *A variant of Nim played on Boolean matrices*, Integers 23 (2023) #G4, Conjecture 1: Gr(U_n) = 0 for every even n ≥ 2, where U_n is the n × n upper-triangular 0/1 matrix and a move deletes a nonzero row or column.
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

## Odd staircase nimbers

The Grundy values for odd n: Gr(U_n) = 1, 1, 1, 2, 2, … (2 for n = 7..19 by computation); Bašić–Gottlieb–Krnc Conjecture 4 says 2 for all odd n ≥ 7. Kıral’s [metadata](https://api.datacite.org/dois/10.5281/zenodo.24741192) claims the entire formula, including 1 at n = 1, 3, 5. The [deposit](https://zenodo.org/records/24741193) was removed on 2 December 2026. This is a historical claim only. A [follow-up on rectairs](https://api.datacite.org/dois/10.5281/zenodo.24750168) also includes staircases.

## Files

- `proof.md`: literature table, the word model, the paper proof of Theorem A, the verification table.
- `check_rule.py`, `check_strategy.py`, `check_matrix.py`: pure Python 3 checkers.
- `queries.log`: literature queries run (arXiv, zbMATH, Zenodo, web).
- The upstream Lean file and the papers are cited, not redistributed.
