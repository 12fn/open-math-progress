# Pyramid Nim: all three conjectures of Curran–Gray–Locke–Low are false

**Standalone repo with paper draft:** https://github.com/12fn/pyramid-nim-conjectures

**Source.** S. J. Curran, D. Gray, S. C. Locke, R. M. Low, "Pyramid Nim", *INTEGERS* 22 (2022) #G2, Conjectures 1, 2 and 3,
and Theorem 6, which is conditional on Conjectures 2 and 3.

**Result.**

| Statement | Smallest failure | Verification |
|---|---|---|
| Conjecture 3 | n = 14: Gr(M_14(13,10)) = 15, conjectured 11 (also k = 11, 12, 13) | **Lean 4, kernel-checked** (`lean/`, `not_conjecture3`) |
| Conjecture 1 | n = 14: Gr(T_14^2) = 10, conjectured 12 | **Lean 4, kernel-checked** (`lean/`, `not_conjecture1`) |
| Theorem 6, even n: Gr(T_n) = n | Gr(T_14) = 13; also Gr(T_18) = 10, Gr(T_20) = 9 (Gr(T_16) = 16 holds) | n = 14 Lean-checked (`Gr_T14`); n = 18, 20 computed |
| Conjecture 2 | n = 21: Gr(M_21(k,k)) = 4, 5, 0, 4 for k = 8, 9, 12, 13, conjectured 1. Holds for every odd n ≤ 19 | three independently written solvers agree (91.5 billion positions); **not formalised** |

**Prior work (audited 19 December 2026).**

**UNCERTAIN.** No prior refutation of [Curran–Gray–Locke–Low’s three conjectures](https://math.colgate.edu/~integers/wg2/wg2.pdf#page=12) (2022) surfaced, but the citing-work search was incomplete and one index missed a [known citation](https://arxiv.org/pdf/2611.16153#page=2).

Theorem 6 for odd n, Gr(T_n) = 1, still holds for every odd n ≤ 21, but it now has no conditional proof behind it.

**Method.**

- The positions reachable from T_n are exactly the down-closed sets of cells, i.e. height vectors with h[i+1] ≥ h[i] − 1, and a
  position splits into independent components at columns of height 1, so its value is the XOR of their values
  (`conjecture2/notes.md`, Lemmas A–C, paper proofs).
- Grundy values are computed exhaustively over that position space.
- For n = 14 the full table of 9,694,845 positions is a certificate that the Lean kernel checks entry by entry with
  `decide +kernel`; the move rule is proved for every n (`move_pos_iff`). The data generator is untrusted.

**Folders.**

- `verify/`: blind solver, certificate and [REPORT.md](verify/REPORT.md) (written from the paper only).
- `lean/`: the n = 14 disproofs. Status, axioms, runtime and memory in [lean/STATUS.md](lean/STATUS.md); definitions mapped to
  the paper in `lean/faithfulness.md`.
- `conjecture2/`: the n = 21 disproof of Conjecture 2, the two further solvers and [notes.md](conjecture2/notes.md).

**Trust.** Every Lean theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. Unpublished and not peer
reviewed; no human mathematician has checked the arguments line by line.

**Re-run.** Set `FC` to a Lean 4.33.1 + Mathlib project and run `lean/build.sh` (about 21 GB of RAM). The solver commands
are in `verify/REPORT.md` and `conjecture2/notes.md`.
