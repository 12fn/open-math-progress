# Referee audit (Opus): grobner-seven-vertices

**Verdict: SOUND.** For both full rooted binary trees on seven vertices (the comb and the balanced tree), the stated binomials form a reduced Gröbner basis under the stated weight order of the kernel of p_u ↦ t^{a(u)}. In the original 128-variable ring the basis has degrees 1 and 2. After identifying repeated columns it is purely quadratic. This holds over every field. I found no error. The issues listed below concern provenance and documentation only.

Audited on 2026-12-20. All independent code is in `work/`. It was written from scratch and none of `check.py` is reused. Singular comes from `passagemath-singular`, installed in `venv/`.

## 1. Monomial map against eq. (1)

* `check.py`, `lean/Model.lean` and the proof all use p_u = ∏_{edges parent→child} t_{u_parent u_child}. The four transition counts are ordered 00, 01, 10, 11. Every vertex is observed, there are two states, one shared matrix and no root factor. This is exactly the model as quoted, and my own enumeration from the parent arrays reproduces the JSON column sets exactly. The comb has 36 distinct columns and 92 linear identifications. The balanced tree has 32 and 96.
* There are exactly two shapes: three internal vertices split as 2+0 or 1+1. Each rooted subtree with at most two internal vertices is unique. Child order does not matter for a homogeneous model.
* **Caveat (minor):** with no network I could not reopen the PDF to confirm that Eriksson's eq. (1) has no root-distribution factor π_{σ_root}. A root factor would refine the columns and change the ideal. The authors' quotation and Eriksson's abstract wording ("every node observed … each edge has the same transition matrix") both indicate it does not. Confirm this against the PDF before publication.

## 2. Independent computation of the toric ideal (`work/`)

| Check | Comb | Balanced |
|---|---|---|
| Every binomial lies in the kernel, with strict weight decrease, distinct leading terms and tails reduced | 469 / 469 | 345 / 345 |
| Buchberger: all S-pairs with overlapping leading terms reduce to 0, own pure-Python reducer | 11,867 pairs, all 0 | 7,163 pairs, all 0 |
| Hilbert function, d = 1…30: number of fibers (sumset) equals number of normal monomials (clique count) | 0 mismatches | 0 mismatches |
| Singular toric ideal I_A by elimination of t from x_i − t^{a_i}, then reduced GB under (a(W),lp), (a(W),dp) and (a(W),revlp) | 469 elements, max degree 2, lead(GB) = lead(Q), Q ⊂ I_A ⊂ (Q) | 345 elements, same |
| Same computation natively in characteristic 2 and 3 | identical | identical |
| dim / degree / h-vector | 4 / 96 / (1,32,59,4) | 4 / 92 / (1,28,61,2) |
| Degree 2: fibers = normal pairs | 197 = 197 | 183 = 183 |

Elimination needs no saturation here: the kernel of K[x]→K[t] is exactly (x_i − t^{a_i}) ∩ K[x]. The weights force every comparison strictly, so the lex tie-break is never used. That is why the leading ideal is the same under all three tie-breaks. Negative controls (dropping a quadratic, swapping lead and tail, perturbing a weight, duplicating a column) each made my checker fail. I spot-checked the logs myself (`audit30.log`, `sing2_*_elim.log`, `sing_charp.log`). The authors' `check.py --proof` also passes when re-run.

## 3. The Gröbner certificate and the all-degree argument

The authors do not rely on Buchberger. They prove instead that every normal monomial is the strict unique weight-minimum of its fiber, using the "chart" lemma (proof.md). I checked the lemma by hand.
* The cost s_i = h·a_i + D·w_i is constant on each fiber up to the weight term. So any competitor of weight ≤ w(fb) has outside cost ≤ S.
* Condition 3 then forces the outside part to equal b.
* The linear independence of the F-columns forces g = f.
* Divisors follow by cancellation.
* Coverage uses maximal cliques of the normal-pair graph, with multiplicity ≤ 1 on unmarked vertices. This is correct because all leading terms are quadratic.

Given unique minima, the leading term of any kernel polynomial has a lighter companion in its fiber, so it is not normal. That proves in(I) = in(Q). This is a valid proof for all degrees, and it is independent of my Buchberger and Singular confirmation, which also settles it.

## 4. "Over every field"

The argument is characteristic-free and valid.
1. Kernel elements split by image, because distinct target monomials are linearly independent over any K. So the unique-minimum argument works verbatim over any K.
2. All rules are monic binomials with coefficients ±1, and reduction maps monomials to monomials, so it is integral.
3. The fiber and cost data are purely combinatorial.

The native char-2 and char-3 Singular runs confirm this independently.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md "Statement and model" | Minor (provenance) | I could not check offline whether eq. (1) has a root factor (see §1). If it did, the computed ideal would be a different, coarser one. Very likely fine, but confirm against the PDF. |
| 2 | proof.md table "Comb 0 0 1 1 3 3" vs `check.py` `inverse_images` | Cosmetic | `check.py` attaches leaves 5 and 6 to vertex 4 (bit 2), giving parents 0 0 1 1 4 4. proof.md and Lean use vertex 3. The trees are isomorphic and the column sets are identical, so the result is unaffected, but the documentation is inconsistent. |
| 3 | RESULT.md "resolves the seven-node case" | Minor (framing) | This settles Conjecture 2 for n = 7 only, as RESULT.md says. Novelty depends on PRIOR.md's search: Eriksson reportedly failed to find a quadratic order at seven nodes. I did not re-audit priority. |
| 4 | Lean | Informational | I did not audit the Lean development. Correctness does not depend on it given §2–3. |

No WRONG or major issue was found.
