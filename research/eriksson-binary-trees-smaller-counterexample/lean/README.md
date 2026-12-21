# Formalization guide

Run `bash runlean.sh` from the project root. The script uses the preinstalled Lean 4.33.1 toolchain and dependencies from `FC`. The four modules compile in dependency order. No downloaded files, generated lists of columns or outputs of the Python checker are inputs to the proofs.

## Correspondence with the model

[Tree.lean](Tree.lean) defines finite full binary trees by the constructors `leaf` and `fork`. The ordering of the children is just for specifying the example. A word on a leaf is a Boolean, and a word on a fork consists of the root Boolean and one word on each child. Thus all vertices are observed. The function `col` adds the ordered edge counts recursively. In `V` the tuple order is 00, 01, 10, 11. The functions `internals` and `tips` count internal ones and leaf ones. The lemma `counts` proves three identities by splitting on the parent and child bits.

The named tree `smallTree` has two initial splits each with a leaf on the side, then the perfect tree of height three. Its 18 edges are checked in `nineteen`. In `family d`, the two splits precede a chain with d−1 perfect side trees, a chain with d−1 side leaves, and a final perfect subtree. Each of those perfect trees has height 2d. The witness words are supplied in `smallB`, `familyB`, `hasA` and `solid false`.

[Obstruction.lean](Obstruction.lean) maps exponents to sums of columns by `transition`. The map `model f` is a ring homomorphism from `MvPolynomial W K` to `MvPolynomial (Fin 4) K`. Theorem `Eriksson.substitution` in [Result.lean](Result.lean) identifies it with evaluation over the coefficient field, taking each variable i to a monomial of coefficient one and exponent tuple f(i). The `encode` function sends entries to indices 0 through 3 in the displayed order.

## Results and logic

* `Eriksson.nineteen` proves `edges smallTree = 18 ∧ Both K smallTree 3`.
* `Eriksson.everyDegree` proves `Both K (family d) d` for all d ≥ 3.
* `Both K t d` is the conjunction of `Needs` for the function from all words to columns and for inclusion of its range. In each case, for every set G of polynomials over K with ideal span equal to the kernel, some member of G has total degree at least d. The field is arbitrary.

The key step `small_ray` shows that a monomial of degree less than d maps to a power of A of degree less than d exactly when every letter has column A. The bound comes from `boundary` and `rigidity`, using the delay before a one can reach a deep leaf. For repeated columns, `point` gives value one to **every** variable with column A. By `agree_low`, evaluation at this point in low degree equals the sum of the coefficients of the target monomials of exponents jA for j < d. Thus it annihilates the low-degree kernel and its ideal. The binomial in `obstruction` evaluates to one.

[Eriksson.twoMonomials](Fiber.lean) verifies the exact fiber in the family. Its elements are multisets of actual column vectors. The theorem proves both directions of the characterization as d copies of A or one B with d−1 copies of Z. The three columns are specified by the last three coordinates, which determine the first because the total is fixed. The paper derives indispensability from this statement. The paper also uses the defining generation property of a Gröbner basis to conclude that no term order evades the lower bounds.
