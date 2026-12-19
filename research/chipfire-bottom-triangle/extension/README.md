# Extension: the shape of F_n and the growth of the number of rows

These are further results on the same paper (Inagaki–Khovanova–Luo, arXiv:2601.09125), proved for all n ≥ 1. Full details are in [REPORT.md](REPORT.md).

**Kernel-checked in Lean** (`lean/ChipFire2.lean`, built on the main development; standard axioms only):
- **`rectangle` (the shape theorem).** Let F_n have N rows and longest length L, and let f and s be the first and last longest rows. Then:
  - every row before f is shorter than L;
  - rows f..s alternate between lengths L and L−1 (the paper's "rectangle");
  - after row s, each row loses one entry;
  - the alternating terms weakly increase;
  - N = s + L − 1.

  This proves the paper's observations that F_n ends with the rectangle followed by the bottom triangle, and that the rectangle is the widest part.
- **`numRows_lt`.** N < 3·4^⌈n/3⌉. The paper's bound is of order 2^n/√n.
- **`numRows_sq`, `numRows_le`, `F_le_binom`.** The intermediate bounds behind `numRows_lt`.
- **`chips_le`.** 2^n ≤ (N−1)·L.

**Human proofs only (not in Lean).** N^(1/n) → 4^(1/3) and L^(1/n) → 2^(1/3), which gives the exponential growth rates of OEIS A390129 and A390355. The explicit-constant bounds are in REPORT.md §3.

**Computer evidence only.**
- The data runs to n = 39.
- A new "tent" conjecture describes the last 4L−10 rows explicitly. It is verified for n = 7, 8 and 10–36, and fails at n = 9.
- One of the paper's observations about alternating filled and unfilled dots holds only for its n = 9 example.

**Re-run.** Set `FC`, then run `lean/check.sh`. It rebuilds all four files in about 1 minute.
