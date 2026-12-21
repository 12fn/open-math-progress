# Lean 4.33.1 with Mathlib

Run from the project directory with the supplied Mathlib build.

```sh
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 sh lean/run.sh
```

The runner concatenates three source files into a single compilation unit, reading imports from the existing local build through the [base runner](../base/base/lean/run.sh). The four printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The following declarations are in namespace `GenomeLaw`.

* [Swaps.lean](Swaps.lean), `dimension`. On a finite state space take a subspace of real functions stable under the indexed pullbacks. Each pair of indices must have two states exchanged by the two indexed operations, fixed by all others and distinguished by some function in the subspace. Lean proves the dimension is at least the number of index pairs by iteratively subtracting the pullbacks and evaluating differences. [Paper §2](../proof.md) constructs those witnesses for the relabeling action on matchings. The general lemma `dimension_by_signs` treats any fixed subset size \(d\) using linear functionals with the specified signs. This also covers the linear independence step with \(d=4\) in the appendix. The construction of the mixed differences, the spectral estimates and the sharp type asymptotic are paper arguments.
* [Prices.lean](Prices.lean), `domination`. For any finite abelian group, target \(b\) and nonnegative prices \(z\) giving cost at least 1 to every list summing to \(b\), there exist valid prices \(y\le z\) with \(y(0)=0,\ y(b)=1\), subadditivity and \(y(i)+y(b-i)=1\). They have sum half the group order and minimize total price. Lean minimizes on a compact box with closed constraints, proves the list replacement bound and rules out a slack pair by lowering one positive price. For the paper use \(b=1\) modulo \(q>1\). Extending by \(0,1\) at those two indices identifies the list condition with the minimal-group inequalities by §5. Removing those indices subtracts 1 from the sum.
* [Cutoff.lean](Cutoff.lean), `cutoff_mod`. For any \(q\ge4\) and independent standard Gaussian coordinates on \(\mathbb Z/q\mathbb Z\), suppose \(X\) lies almost surely below or equal to each linear form whose coefficients are valid prices with endpoints and pair equalities as above. Lean proves the law of \(X\) differs from every real Gaussian law, with any mean and nonnegative variance. The formalization checks two explicit prices, their squared-norm gap, the moment generating functions of the linear combinations, and both expectation inequalities. It uses the finite choice \(t=(4|\mu|+1)/(v_+-v_0)\) to contradict both inequalities together. The minimum defining \(L_q\) satisfies the required upper bounds pointwise by (11) and the extension. Its continuity is proved on paper.

These are separate general lemmas. The combinatorial model, integer distance, linear programming duality, cycle limit, transfer and moment convergence in the theorem use the paper proof. The executable certificate checks are also separate.
