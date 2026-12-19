# Chip-firing on N²: the bottom-triangle conjecture (Inagaki–Khovanova–Luo, Conjecture 7.3)

**Standalone repo with paper draft:** https://github.com/12fn/chipfire-bottom-triangle


**Source.** R. Inagaki, T. Khovanova, A. Luo, "Chip-firing on the lattice of nonnegative integer points", arXiv:2601.09125v2, Conjecture 7.3.

**Problem.** Start 2^n chips at the origin of the directed lattice N² and fire until stable. F_n records the total number of chips that ever reach each vertex; row i is the antidiagonal x+y = i. The *bottom triangle* is the largest run of final rows in which each row has one entry fewer than the row before. The conjecture (observed by the authors for n ≤ 12): the number of rows in the bottom triangle equals the length of the longest row minus 1.

**Result: proved for every n ≥ 1. The whole proof is kernel-checked in Lean 4** (Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`/`native_decide`). For n = 0 the statement fails trivially (F_0 is the single row (1)); the paper's Section 7 assumes n ≥ 1.

**Prior work (audited 19 December 2026).**

[Inagaki, Khovanova and Luo](https://arxiv.org/pdf/2601.09125v2#page=15) reported observations through n = 12 and proved properties of minimal rows and one-step length changes. [Formal Papers](https://github.com/google-deepmind/formal-papers-2026/blob/74af66e0efa81b88015ad1a417c9749fe05e2636/arxiv/2601.09125/Papers/arxiv_2601_09125/BottomTriangle.lean#L739-L754) ([5 and 7 December 2026](https://github.com/google-deepmind/formal-papers-2026/commits/main/arxiv/2601.09125)) stated the general proposition in Lean and proved it for 1 ≤ n ≤ 9. [A390129](https://oeis.org/A390129) and [A390355](https://oeis.org/A390355) give row counts through 37 and maximum lengths through 36 without determining intermediate shapes.

The audit found no earlier general proof of the bottom-triangle equality or the [extension](extension/) giving the alternating rectangle, N = s + L − 1, N < 3·4^⌈n/3⌉ and both root-growth limits. The auxiliary bound 2ⁿ ≤ (N−1)L follows directly by counting stable chips.

**Proof idea** (full human proof in [REPORT.md](REPORT.md) §2):
- **Reduction.** The firing counts u_r(j) = ⌊F/2⌋ evolve by floor-averaging, u_{r+1}(j) = ⌊(u_r(j−1)+u_r(j))/2⌋. The conjecture follows once the row lengths never go down, down, up.
- **Invariant.** A "bell shape" (the second differences never go −, +, −) is preserved by floor-averaging, for arbitrary integer sequences.
- **Backward induction.** A down-down-up would force a row starting 1, 2, ≥4. Bell shape forces its predecessor to start 1, 2, 3, ≥5, and so on back to row 0, which is a single pile: contradiction.
- The paper's Theorem 6.1, Lemma 7.1 and Proposition 7.2 are not needed.

**Verification.**
| Check | Result |
|---|---|
| `lean/check.sh`: clean rebuild of all 3 files (1,120 lines) | passes in about 35 s, 1 core; main theorem `ChipFire.conjecture_7_3`, plus non-vacuity `conjecture_7_3_nonvacuous` |
| `check.c`: every invariant and the conjecture, n ≤ 33 | all hold (evidence only; not used by the proof) |
| `lemmas.py`: the lemmas on about 3.3 million random integer sequences | no failure |

**Faithfulness notes.**
- The Lean `F` is the recurrence F(x,y) = ⌊F(x−1,y)/2⌋ + ⌊F(x,y−1)/2⌋ with F(0,0) = 2^n. Its equality with the chip-firing process is the paper's own observation (proof of its Lemma 2.3) and is not formalised.
- `BottomTriangle` encodes the paper's definition: "the largest set of rows at the bottom of F_n such that each next row has one fewer entry than the previous one". The paper's worked example (rows 13 → 2, so 12 rows) and Figure 4 (F_4) agree with it.

**Extension** ([extension/](extension/README.md), Lean-checked): the full shape theorem (rectangle, then bottom triangle; N = s + L − 1), the bound N < 3·4^⌈n/3⌉ on the number of rows (exponentially better than the paper's), and 2^n ≤ (N−1)L.

**Re-run.** Set `FC` to a Lean 4.33.1 + Mathlib project directory, then run `lean/check.sh`.
