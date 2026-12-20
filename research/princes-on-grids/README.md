# The princes problem: every grid has an irregular dominating labelling, except 2 × 2 and 4 × 2

**The conjecture.** G. Chartrand, P. Zhang, "A chessboard problem and irregular domination", Bull. Inst. Combin. Appl. 98 (2023) 43–59, Conjecture 3.4: "All (m + n − 2) princes problems on an m × n chessboard for m ≥ n ≥ 2 have a solution except when (m, n) ∈ {(2, 2), (4, 2)}."

A prince of range k attacks exactly the squares at distance k, counting horizontal and vertical steps. The task is to place princes with different ranges, chosen from 1, 2, …, m + n − 2, on different squares so that every square is attacked, including the occupied ones. Not every range has to be used.

**Already known.** Chartrand and Zhang settle boards of width 2, 3, 4 and 5, and every board with both sides at most 8, including the two exceptions (Theorems 2.3, 2.4 and 2.6, Proposition 2.7). Their constructions also extend a labelled path and patch the boundary.

**New here.** Every board with 6 ≤ n ≤ m and m ≥ 9, which completes the conjecture. We found no earlier proof or claim for these boards (search of 19 December 2026; two dissertations and one book chapter on the subject could be read only as abstracts or previews).

## The idea

Take two neighbouring rows A and B in the middle of the board and a column x near its centre. For i = 0, 1, 2, … place

- range 3i + 1 in row A, column x + i;
- range 3i + 2 in row B, column x + i + 1;
- range 3i (i ≥ 1) in column x − 1 − i, in row A if i is even and row B if i is odd.

This one pattern attacks every square of the infinite plane, by a short case check mod 4. The proof then cuts it down to the board:

| Boards (m columns, n rows) | How they are covered |
|---|---|
| m ≥ 2⌈n/2⌉ + 4 | The pattern fits as it is. No computer needed |
| Nearly square, ⌈n/2⌉ ≥ 8 | The pattern, plus at most four large ranges near the corners that replace the pieces falling off the board. No computer needed |
| The rest: n ≤ 14, m ≤ 17 | Finite check. The same construction works except on 18 boards: 16 have explicit solutions in [base.txt](base.txt), and the other two are the exceptions |

The full proof is two pages: [PROOF.md](PROOF.md). There, N stands for m. The Lean proof handles the nearly square boards with a simpler, uniform rule for the corner repairs.

## What has been checked

- **Lean, the whole theorem** ([lean/](lean)): `princes` in `Princes.lean`, for all m ≥ n ≥ 2, with Mathlib's own graph distance. `Restate.lean` proves a second version in the wording of the problem. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Run `FC=/path/to/mathlib-project lean/build.sh`; it takes about 15 seconds. Rebuilt from clean on a second machine, with the same result.
- **Program from the proof text** (`python3 check/verify.py 60`): builds and tests every board up to 60 × 60 and seven larger ones, checks the 16 explicit solutions, and shows by exhaustive search that 2 × 2 and 4 × 2 are impossible. It works out the corner repairs for itself and does not read them from the table in the proof.
- **AI referee from a second vendor** ([audit-astra/AUDIT.md](audit-astra/AUDIT.md)): verdict SOUND. It re-derived the repair table and checked all 43 repairs, wrote its own construction and checkers, tested boards up to 100,000 columns, and gave a proof by hand that 4 × 2 is impossible. Its notes mention a few working files that are not included here, so its last script (`compare.py`) will not run from this folder.
- **Other code:** `check/construct_from_table.py` builds the labelling from the printed repair table, and `check/check2.c` is a separate checker.

**Status.** Proved and fully checked in Lean. Not peer reviewed and not yet read by a human mathematician. The proof and programs were written by AI models.
