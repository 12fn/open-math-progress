# Scope of the Lean checks

**Lean does not prove the count.** It checks part of the algebra in [proof.md, section 4](../proof.md#4-excluding-all-proper-face-solutions).

Run `bash check.sh` in this folder. It uses the toolchain and the compiled Mathlib of a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and changes nothing there. Set `FC` to its place. The default is `~/lean/formal-conjectures`. We used Lean 4.33.1. Lean is run with one worker and a memory limit of about 2.5 GB.

The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, or on some of these. The finite theorems use `decide +kernel`. The script `mutate.py` compiles the first case as a control. It then requires an error at the affected proof when a relation is changed, and when the final pair of coefficients is set to zero.

## General algebra

In `Obstruction.lean`, `Binding.triple` gives the two ratios of §4 of the proof from two linear equations in three terms. Read $`(a,d),(b,e),(c,f)`$ as the three columns, and $`u,v,w`$ as monomial values.

`Binding.obstruction` is a field-independent version of the final obstruction. Use $`E=\mathbb Z^6`$, $`X(e)=x^e`$, $`K=\mathbb C`$. Take the four differences as `basis` (no independence assumption), indexed by `D`, and the four ratios as `known`. Here $`X(e_i-e_0)=X(e_i)/X(e_0)`$ by multiplicativity and nonvanishing. Take `I` to index both shifted rows $`(r,h)`$ and columns $`(a,k)`$, and `T` to index the terms of the remaining support. Use

* `coeff (r,h) i` equal to $`C_{ri}`$, `shift (r,h)` equal to $`ht`$, `term i` equal to $`f_i`$, and `col (a,k)` equal to $`b_a+kt`$.
* `dest (r,h) i` equal to $`(a_i,(h+k_i)\bmod m)`$, and `rel (r,h) i` equal to $`v_i+\lfloor(h+k_i)/m\rfloor L`$.

The hypothesis `relations` follows by adding $`ht`$ to each term identity and substituting $`mt=DL`$. The theorem evaluates integer combinations, groups the shifted equations by column, and derives a contradiction using the determinant of `Binding.lifted`. In particular the relation values need no choice of a cube root.

## Concrete arithmetic

`Cases.lean` is self-contained. It has general definitions, followed by the five records. `python3 emit.py` prints the file again with the records taken from the certificate, and `verify.sh` compares the two. The renderer transcribes the JSON data and orders the components by size, breaking ties by support index.

* `term` uses support numbers $`0,1,2`$ for $`P,N,Q`$, the quotient and remainder on division by three for the row index or pair index and the column, and the zero-sum exponent formula in §§1–2. `coeff` directly multiplies the selected constants and rectangle entries at the displayed sample, for the subset and its complement. `two_columns` checks all within-support pairs.
* `differences` and `ratios` take two differences and the corresponding signed minors for each triple. `identities` checks the two types of exponent equality in §4. `bounds` ensures all numerator and denominator factors are nonzero and the relevant powers lie between $`-6`$ and $`6`$.
* For each ratio $`q_j=A_j/B_j`$ multiply the matrix by the common nonzero scalar $`\prod_j (A_jB_j)^6`$. Then the scaled value of $`q^v`$ is $`\prod_j A_j^{6+v_j}B_j^{6-v_j}`$, computed in `weight`. `entry` uses $`v=v_i`$ or $`v_i+L`$ according to the carry. `laplace` uses first-row expansion with fuel equal to matrix size. `id1` through `id5` check the relations and bounds, and `det1` through `det5` check the resulting integer determinants are nonzero.

These are partial formal results. The identification of list computations with the abstract matrix theorem, including correctness of the expansion and the specialization argument, is on paper. The geometry, orbit coverage, mixed volume, Bernstein theorem, generic smoothness argument and descent are outside this Lean development. There is no end-to-end Lean theorem asserting the count.
