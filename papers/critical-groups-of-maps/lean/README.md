# Graphs of small exponent, in Lean 4

[JacobianExponent.lean](JacobianExponent.lean) proves Section 6 of [the paper](../paper/paper.pdf) in Lean 4 with Mathlib: the results on **graphs** that the last steps for maps need. **Nothing about maps is in Lean.** The definitions are at the top of the file.

**Most of these results are known, and they are not ours:**

- **Exponents 1, 2, 3:** L. Gaudet, D. Jensen, D. Ranganathan, N. Wawrykow, T. Weisman (arXiv 1410.5144) and H. Lheem, D. Li, C. J. Quines, J. Zhang (arXiv 1910.06442).
- **Exponents 4 and 5:** contained in the classification of the connected regular matroids of Jacobian exponent at most five that A. Nifa announces in the abstract of [doi:10.5281/zenodo.23548043](https://doi.org/10.5281/zenodo.23548043) (October 2026).
- **The two counterexamples to conjectures:** A. Nifa, [doi:10.5281/zenodo.22859833](https://doi.org/10.5281/zenodo.22859833) (20 September 2026). The file formalises a proof of our own, found later than Nifa's. The results are Nifa's.

We have read only the abstracts of Nifa's papers. They do not mention the group (ℤ/3)ʳ ⊕ ℤ/2.

No `sorry`, no `native_decide`. The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The expected output is in [axioms.txt](axioms.txt).

## Theorems

Bₙ: two vertices with n parallel edges. Cₙ: cycle. Kₙ: complete graph. Pₙ[2K₁]: path with n vertices, every vertex doubled. "Exponent" is the exponent of the Jacobian.

| Name in the file | Plain statement | Source |
|---|---|---|
| `exponent_one_iff`, `exponent_two_iff`, `exponent_three_iff` | 2-connected with exponent 1, 2, 3: exactly B₁; B₂; B₃ and C₃ | known, see above |
| `exponent_four_iff` | 2-connected with exponent 4: exactly C₄, B₄, K₄ | Nifa |
| `exponent_five_iff` | 2-connected with exponent 5: exactly C₅, B₅, the triangle with one doubled edge, K₅ | Nifa |
| `exponent_le_five_list`, `exponent_le_five_bounds` | The 11 graphs of exponent at most 5; at most 5 vertices and 10 edges | Nifa |
| `finiteConjecture_of_le_five`, `boundedConjecture_of_le_five` | Conjecture 1.1 of arXiv 1910.06442 for k ≤ 5 | Nifa |
| `jac_three_two` | Proposition 2 of the paper: 2-connected with Jacobian (ℤ/3)ʳ ⊕ ℤ/2 means r = 0 and B₂, or r = 1 and B₆ or C₆ | the paper |
| `doubledPath_kills`, `doubledPath_twoConnected`, `doubledPath_simple`, `jacExp_doubledPath` | Pₙ[2K₁] is simple and 2-connected (n ≥ 2), 8 kills its Jacobian, and the exponent is exactly 8 for n ≥ 3 | Nifa |
| `not_finiteConjecture`, `not_boundedConjecture`, `conjecture_false` | So Conjecture 1.1 fails for every k ≥ 8 | Nifa |
| `jac_doubledPathPlus`, `doubledPathPlus_kills`, `doubledPathPlus_twoConnected`, `doubledPathPlus_simple` | Pₙ[2K₁] with one more edge inside the first pair is simple and 2-connected and has the Jacobian (ℤ/8)ⁿ⁻¹ (n ≥ 2) | Nifa |
| `not_rankConjecture_eight`, `rankConjecture_false` | So Conjecture 36 of arXiv 1410.5144 fails for n = 8 | Nifa |
| `rankConjecture_of_le_five` | Conjecture 36 holds for 2 ≤ n ≤ 5 | follows from the lists |
| `not_rankConjecture_one` | For n = 1 its wording fails for a trivial reason: a single edge has the trivial group (ℤ/1)ᵏ for all k | remark |

Tools:

| Name in the file | Plain statement |
|---|---|
| `lemma1_i`, `lemma1_ii`, `IsPotential.reciprocity`, `foster`, `lemma1_v` | **Lemma 7** (i) to (v) of the paper (the names come from an older numbering) |
| `lemma2_a`, `lemma2_b`, `lemma2_c` | **Lemma 8** (a) to (c) of the paper |
| `jacExp_ne_zero`, `two_mul_numEdges` | Some positive number kills the Jacobian of a connected graph; the sum of the degrees is twice the number of edges |
| `jac_banana`, `jac_complete` | Jac(Bₙ) = ℤ/n; Jac(Kₙ) = (ℤ/n)ⁿ⁻² for n ≥ 2 |
| `jac_cycle_three`, `jac_cycle_four`, `jac_cycle_five`, `jac_cycle_six`, `jac_trianglePlus` | Jac(Cₙ) = ℤ/n for n = 3, 4, 5, 6; ℤ/5 for the triangle with one doubled edge |

## What to check by eye

- A multigraph is a symmetric function m : V → V → ℕ with zero diagonal, V finite. No loops.
- The Jacobian is the group of integer functions on V with sum 0, modulo the image of the Laplacian.
- `TwoConnected` is the definition of the paper: at least two vertices, connected, and connected after the removal of any one vertex. `Biconnected` also allows the graph with one vertex, as both arXiv papers do.
- The exponent is `AddMonoid.exponent` of Mathlib, which is 0 if no positive number kills the group. The statements on conjectures say "not 0"; by `jacExp_ne_zero` this excludes nothing.
- "Finitely many" means up to isomorphism.
- That Pₙ[2K₁] with one more edge is the graph Nifa uses for (ℤ/8)ʳ is our reading. The numbers of vertices and edges agree with the abstract.

## Differences from the proofs in the paper

- Exponents 4 and 5: Foster's theorem is not needed. If all wₑ are 2 and there are no parallel edges, the two ends of every edge have the same other neighbours, so the graph is complete.
- Exponent 5, Steps 1 and 2: an edge with multiplicity 2 is treated at the start and gives the triangle with one doubled edge. After that the graph is simple.
- Proposition 2: Foster's theorem is used as in the paper, with a short proof from Lemma 7(iii).

## Not in the file

- Everything on maps (Theorems 1, 2 and 4 of the paper) and Theorem 3 (graphs with a large last factor).
- That the graphs with Jacobian (ℤ/8)ʳ are planar.
- Exponents 6 and 7, regular matroids, and the other results of Nifa.

## Check it

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes about 10 seconds and ends with `LEAN CHECK PASSED`.

## Status

The proofs are checked by Lean. The Lean code was written by a Claude model (Anthropic). Another AI session, the one that wrote the present text of the paper, compiled it, changed only comments, and compared the definitions and the statements on exponents 1 to 5, on (ℤ/3)ʳ ⊕ ℤ/2 and on the two counterexamples with the paper. No human expert has checked it.
