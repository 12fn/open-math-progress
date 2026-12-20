# Referee audit (Opus): Eriksson Conjecture 2, nine vertices

**Verdict: SOUND** (gaps are interpretive or provenance only)

Claim: for each of the three full rooted binary trees on nine vertices, the kernel of
p_u ↦ ∏_{edges v→z} t_{u_v u_z} (over K[t00,t01,t10,t11], any field K) has a reduced Gröbner basis
of degree ≤ 2. After identifying repeated columns, that basis is purely quadratic.

## 1. Model and ideal versus equation (1)

* `check.py`, `lean/Model.lean`/`Polynomial.lean` and my `gen.py` all use the same map,
  p_u ↦ t^{a(u)}. Here a(u)_{ij} counts directed edges whose parent is in state i and whose child is
  in state j. Every vertex is observed, there is one shared 2×2 matrix of indeterminates, and there
  is no root factor and no stochastic constraint. This is the model the refereed seven-vertex base uses.
* **Repeated columns.** In the 512-variable ring, words with equal transition counts give linear
  binomials p_u − p_{r}: 446 for comb, 449 for fork, 448 for split. So in that ring no purely
  quadratic Gröbner basis can exist, and "quadratic" there has to mean "degree ≤ 2". The precise
  statement proved has two parts:
  * **(a)** The toric ideal of the *point configuration* is the ideal of the 66, 63 or 64 distinct
    columns, one variable per column. It has a reduced Gröbner basis consisting **only of quadratic
    binomials** for an explicit weight order.
  * **(b)** In the 512-variable ring, the kernel has a reduced Gröbner basis made of those
    quadratics plus the linear identifications.

  Reading (a) is the standard meaning of "toric ideal of a configuration". It is the reading under
  which Eriksson's conjecture is non-vacuous, and it is the convention the base result uses. Under
  either reading the claim is the full conjecture for n = 9, not a weaker statement.
  Gröbner-degree ≤ 2 implies quadratic generation, not the other way round, so this is the strong
  form.
* **Shapes.** `gen.py` independently enumerates full binary trees with 4 internal nodes. There are
  3 (Wedderburn–Etherington), and they match the comb, fork and split parent arrays exactly.

## 2. Characteristic independence

The argument is combinatorial: the initial ideal is spanned by the non-minimal monomials of each
fiber. That is characteristic-free for any toric ideal, because the kernel over any K is spanned by
binomials x^u − x^v with Au = Av. The proof shows:
* the leading pairs are exactly the non-minimal degree-2 monomials;
* every normal monomial is the **unique** weight-minimum of its fiber in every degree. This is shown
  with the chart lemma: an integer supporting form, a finite price budget and an exact ℤ-lattice
  test.

I re-derived the chart lemma (price of a competitor ≤ S, y = b by condition 3, then g = f by
independence of the free columns). It is correct. No step divides by an integer, and all binomials
have unit coefficients, so there is **no gap in characteristic 2 or 3**. The Lean theorem
`Nine.polynomialGB` is stated for an arbitrary `[Field K]`. I also checked char 2 and 3
computationally (below).

## 3. Independent recomputation (my code: gen.py, compare.py, *.sing)

`gen.py` builds the columns from the parent arrays. It does not use their bit encoding. The
weights are read from the printed tables in proof.md. Singular 4.4.1 (pip `passagemath-singular`)
then computes the toric ideal **from scratch by elimination**,
⟨x_i − t^{a_i}⟩ ∩ K[x], and then a reduced Gröbner basis in the order (a(w), lp) with
x_0 > x_1 > …, which is their weight order with lexicographic ties.

| Shape | char 0 | char 2 | char 3 | Result |
|---|---|---|---|---|
| Comb (66 vars) | 1820 quadrics | 1820 quadrics | 1820 quadrics | identical to `certificates/comb.json` reductions (lead and tail) |
| Fork (63) | 1619 quadrics | 1619 quadrics | — | identical to `fork.json` |
| Split (64) | 1693 quadrics | 1693 quadrics | — | identical to `split.json` |

Every element has a degree-2 lead and a degree-2 tail. This is an independent proof (modulo
trusting Singular) that the stated reduced GB is correct for all three shapes over ℚ and GF(2),
and for the comb also over GF(3).

## 4. Their checks

* `python3 -B check.py --proof` passed in 0.5 s under a 6G scope. I read the checker. The pair
  uniqueness logic, the Bron–Kerbosch coverage, the price and budget enumeration and the Cramer plus
  full-row lattice test are correct. The empty-F case is handled: the empty determinant is 1.
* Lean: I copied the tree into audit-opus/build and ran `emit.py --check` (the sources match the
  JSON). `lean/run.sh` then took 3m08s under MemoryMax=6G on 3 cores. It had no errors and no sorry.
  `Nine.polynomialGB` reports exactly [propext, Classical.choice, Quot.sound]. The statement gives
  finiteness, span = `RingHom.ker (model T)`, degree ≤ 2 elements and leading-monomial
  divisibility for every nonzero kernel element, for every field. That is a genuine GB statement
  for the 512-variable ring. `model` is `eval₂Hom C (fun w => monomial (counts T w) 1)`, and
  `column` sums the eight edge indicators of the stated parent arrays.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md "Statement" / RESULT.md | Minor (provenance) | I had no network, so I could not reopen math/0401175 to confirm that eq. (1) has no root-distribution factor. This is the same caveat as the base audit, and it should be confirmed against the PDF before publication. A root factor would change the configuration (5 rows) and the ideal. |
| 2 | RESULT.md lead paragraph | Minor (framing) | The theorem should state explicitly that "quadratic Gröbner basis" is meant for the configuration of distinct columns (reading (a)), and that in the 512-variable ring the reduced GB has degree ≤ 2 with unavoidable linear forms. The text says both things, but in two places. |
| 3 | lean/faithfulness.md | Minor | Lean proves the result for the three fixed parent arrays with a possibly redundant basis. Exhaustion of shapes, relabelling invariance and reducedness are paper plus Python only. All three are easy, and I checked them independently. |
| 4 | runlean.sh | Info | It uses `MemoryMax=8G`, which is above the 6G house cap. It ran fine under 6G. The script also writes build artifacts into lean/ in the source tree. |
| 5 | RESULT.md "Scope" | Info | This settles n = 9 only. There is no claim for general trees, and the priority search was partly rate-limited, as the authors disclose. |

## Bottom line

The statement is the right one: the strong (GB) form, for all three shapes, over every field. Their
certificates match a from-scratch Singular elimination plus Gröbner computation exactly, over ℚ and
GF(2) for all shapes and over GF(3) for the comb. Their checker and the Lean build both pass under
the cap. Nothing is broken. The only open item is confirming the no-root-factor reading of eq. (1)
against the PDF.
