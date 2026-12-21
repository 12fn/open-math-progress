# Scope of the Lean proof

The main theorem is `Nine.polynomialGB` in [Polynomial.lean](Polynomial.lean). For each of the three values of `Nine.Shape` and any field `K`, it proves all four claims below for the specified `basis T K` and Mathlib monomial order `order T`.

1. The basis is finite.
2. Its ideal span equals the kernel of `model T`.
3. Every member is a nonzero kernel polynomial of total degree at most two.
4. Every nonzero polynomial in the kernel has leading monomial divisible by that of a basis member.

The last comparison uses the componentwise order on exponents `(order T).degree g ≤ (order T).degree f`. It expresses divisibility. The term order selects the two leading exponents before this comparison.

## Correspondence with [Eriksson, equation (1)](https://arxiv.org/pdf/math/0401175#page=1)

| Model | Lean definition |
|---|---|
| Trees | [Model.lean](Model.lean) uses parents 0,0,1,1,p,p,q,q for vertices 1 to 8. The values of (p,q) are (3,5) for comb, (3,4) for fork and (2,3) for split. |
| Fully observed words | `Word9 = Fin 512`. The state at vertex i is bit 8−i, with bit 0 least significant. |
| Transition counts | `edge` selects one unit vector in order 00,01,10,11. `column` adds it over the eight edges. The natural exponent vector `counts` recovers exactly this integer vector by `counts_spec`. |
| Ring map | `model` takes `MvPolynomial Word9 K` to `MvPolynomial (Fin 4) K` by evaluation. The theorem `model_X` identifies each generator image as the monomial of its counts with coefficient one. |
| Auxiliary map | `phi` acts on exponents by `transition`, addition of the columns in ℤ⁴. Its target is `AddMonoidAlgebra K V`. The theorems `agrees` and `ker_model` prove that including ordinary polynomial exponents in ℤ⁴ gives this map and preserves the kernel. |
| Monomial order | [Order.lean](Order.lean) uses nonnegative integer weight followed by Mathlib lex. In [Model.lean](Model.lean), `rep` selects the first word in increasing order for each column. `wt` adds an extra unit for each occurrence of a nonrepresentative. |

## Verification strategy

The generic criterion, support argument and order construction are adapted from [the seven-vertex Lean development](../base/lean/faithfulness.md).

* [Criterion.lean](Criterion.lean) proves the chart lemma for arbitrary multiplicities. A cut is a linear form vanishing modulo a stated integer on all free columns. Modulus zero expresses exact equality. These tests give necessary conditions for lattice membership. The checker proves they already exclude every competitor. Other tests recover each free multiplicity. The skip-or-take recursion in `scan_sound` fails on fuel exhaustion. Hence the fuel cannot silently cut short an accepted enumeration.
* [Cover.lean](Cover.lean) branches on the presence or absence of a variable. Each excluded pair needs a strictly cheaper pair with equal image. At a leaf the variables still possible belong to a chart and every bounded variable has a strictly cheaper square replacement. This proves support coverage independently of the Python clique enumeration.
* [emit.py](emit.py) builds the `Data` modules for the charts, the `Tree` modules for parts of the branching proof, and the final [Comb](Comb.lean), [Fork](Fork.lean) and [Split](Split.lean) proofs of `normal_min`. The files are split to keep the compiled modules small. The finite tests use `decide +kernel`. Lean checks the resulting proofs, including the covering and congruence witnesses, without assuming that the generator or the Python checker is correct.
* [Model.lean](Model.lean) verifies the weighted column configuration in both directions against all words. Its theorem `has_move` turns a distinct competitor of no greater weight into a strictly decreasing move of degree one or two. [Result.lean](Result.lean) uses coefficient cancellation in each fiber to find a competitor for the leading term. [Finish.lean](Finish.lean) proves finiteness and uses Mathlib's division theorem to prove generation. [Polynomial.lean](Polynomial.lean) transports the result to the ordinary polynomial ring.
* [Mutation.lean](Mutation.lean) verifies acceptance and then rejection after replacing every modulus by one in a nontrivial chart for each shape.

## What remains on paper

The Lean set `basis` uses all strictly weight-decreasing binomials of equal image and equal degree one or two. It can be redundant. The smaller **reduced** bases, their counts and the purely quadratic presentation on distinct columns follow from the explicit checks and [written proof](../proof.md). The classification of rooted trees and transport by relabeling are on paper. Lean quantifies over the three specified parent arrays.

Run `bash runlean.sh` at the project root. It checks the generated sources against the JSON and recompiles the local modules with Lean 4.33.1, using the prebuilt dependencies in `FC` (default `$HOME/lean/formal-conjectures`). The reported axiom dependencies of `Nine.polynomialGB` are `propext`, `Classical.choice` and `Quot.sound`.
