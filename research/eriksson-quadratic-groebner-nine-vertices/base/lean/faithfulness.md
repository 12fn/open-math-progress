# What the Lean theorem means

The main statement is `Seven.quadratic` in [Result.lean](Result.lean). For each value of `Seven.Shape` and every field `K`, it proves

```lean
QuadraticGB T (order T) (basis T K)
```

The source is [Eriksson, equation (1), definition of the configuration and Conjecture 2](https://arxiv.org/pdf/math/0401175). Here is the correspondence.

| Paper object | Formal object |
|---|---|
| The two seven-node binary trees | `Shape.comb` and `Shape.balanced`. The edges in `Seven.column` in Model.lean are 01, 02, 13, 14 and either 35, 36 or 25, 26, using vertex numbers 0 through 6. |
| State assignment to every vertex | `Word7 = Fin 128`. Bit 6 is vertex 0. Bit 0 is vertex 6. Each word therefore encodes exactly one of the seven-bit labelings. |
| Transition column | `edge` returns the relevant unit vector, `column` adds the six vectors in row order 00, 01, 10, 11. The same coordinates are used on every edge. |
| Joint coordinate ring | Mathlib `MvPolynomial Word7 K`, with exponent vectors `E`. The paper uses the complex field. |
| Parameter map | `transition` adds the columns using `Finsupp.toMultiset`. The ring homomorphism `phi` acts by this map on exponents. The theorem `phi_X` identifies each generator image explicitly. The target `AddMonoidAlgebra K V` has exponent group ℤ⁴. All images have nonnegative exponents. Including ordinary polynomials into this Laurent ring sends distinct monomials to distinct basis vectors and is injective, so the kernel is unchanged. |
| Term order | `order` in Order.lean is a Mathlib `MonomialOrder`. `Ranked` orders exponents by nonnegative integer weight and breaks ties by Mathlib lex. The function `wt` adds a penalty of one per nonrepresentative. `rep` selects the first word in increasing order. |
| Gröbner basis | `QuadraticGB` requires nonzero kernel elements of total degree at most two and, for every nonzero kernel polynomial, a member whose leading exponent is componentwise at most its leading exponent. This is precisely leading monomial divisibility over a field. The equivalence to generation by division is given in [proof.md](../proof.md). |

## Proof structure and independence

* [Criterion.lean](Criterion.lean) proves the chart argument for arbitrary multiplicities. A `Cut` is a row and modulus. The row evaluates to zero modulo its modulus on all free columns. Modulus zero means exact equality. Cuts are only necessary tests for lattice membership. The checker verifies that they already exclude all alternatives. Separate row tests recover each free multiplicity. `scan_sound` justifies the skip-or-take recursion. Exhausting its fuel returns false, so its fuel cannot truncate a successful proof. `chart_min` handles divisors by multiplication and cancellation.
* [Cover.lean](Cover.lean) proves coverage by branching on absence or presence of a letter. Each exclusion must exhibit a strictly cheaper pair with the same sum. At a leaf the possible letters lie in a chart, with a cheaper square replacement for each bounded letter. Thus the Lean proof does not assume an enumeration of maximal cliques or the correctness of the Python lattice code.
* [Seven.lean](Seven.lean) instantiates these results. [emit.py](emit.py) supplies data and proof expressions from the JSON, including cuts and the branching tree. All finite acceptance proofs use `decide +kernel`. The generator cannot establish any theorem by itself. Run `python3 lean/emit.py --check` at the workspace root to compare its output byte for byte.
* [Model.lean](Model.lean) checks the configuration against all original columns in both directions. `has_move` proves that a distinct competitor of no greater weight forces a strictly decreasing move in degree one or two on the original variables. [Order.lean](Order.lean) proves the order properties. [Result.lean](Result.lean) uses coefficient cancellation in a fiber to find the competitor of the leading term and proves the stated divisibility.
* [Mutation.lean](Mutation.lean) checks acceptance before and rejection after changing every modulus to one in one nontrivial chart per tree. Its other tests of the chart, including free-column independence, are left intact.

## Boundaries

The Lean set `basis` contains **all** strictly weight-decreasing equal-image binomials of equal degree one or two, allowing redundant elements. It is finite since there are finitely many such monomials. The smaller explicit reduced bases and counts are proved by the Python certificate and the paper argument. The Lean existence theorem needs neither a count nor a minimality assumption. The classification of the two shapes, transport by relabeling, and the elementary Laurent inclusion are explained on paper. Lean does not quantify over a separate abstract type of rooted trees.

Run `FC=~/lean/formal-conjectures bash runlean.sh` from the workspace root. It reads the specified Lean toolchain and existing package builds and recompiles all local modules. The reported dependencies of `Seven.quadratic` are `propext`, `Classical.choice` and `Quot.sound`.
