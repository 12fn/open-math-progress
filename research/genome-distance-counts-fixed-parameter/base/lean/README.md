# Lean 4.33.1 verification

With the existing Mathlib build, run from the project directory.

```sh
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 sh lean/run.sh
```

The runner streams [the supplied kernel](../base/lean/Kernel.lean), [Chromosomes.lean](Chromosomes.lean) and [Aggregate.lean](Aggregate.lean) as a single compilation unit. It uses the existing offline setup from the base. The printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

## Statements and scope

In the namespace `Signed.Chromosomes`, the index `m` in `weights` and `functional` is the number of contraction steps. The input weight is \(n=m+1\). The index `h` selects the coefficient of \(u^h\), with zero outside the allowed range.

* `delta_vals` proves that the sum of the three partial derivatives implements the new closing term on arbitrary products indexed by lists. The corresponding list operation `closeOne` shortens each occurrence of size \(j\) with weight \(j\). The base operation `step` handles the remaining terms in [the paper](../proof.md), (2) summed with weights \(j\).
* `compression` identifies the iterated coefficient functional with the list recurrence. The base functional is zero unless \(h=1\). At every step the old operator acts at the same \(h\) and the new derivative acts at \(h-1\).
* `delta_mon` and `compute` prove the new monomial shift and the table recurrence (9) before prefix optimization. `count_by_chromosomes` proves the evaluation of a product against this table equals \(2n!\,[u^h]D_u(p)\) given the initial and weighted contraction laws. Zero parts represent endpoints and are interpreted as in §§1–2 and 7.
* `byCycles` is a sum over ordered choices of whole cycles with multiplicity `choices`. It keeps a function of the full list. In `dynamic` the state consists only of the remaining size, accumulated mark index, and three auxiliary exponents. `dynamic_eq` proves equivalence to summing the expanded products against arbitrary weights. Both recursions have a termination proof by size.
* `joint_count` identifies the initial value of (17) with \(2^n n!(n-1)!\) times the desired integer given the matching hypotheses. The additional premise is the §1 double count in aggregate form. The sum over choices of gray matching, weighted by the accepted mark and the auxiliary count, is \(L_n\) times the target count. Mark increments are arbitrary natural numbers and the acceptance function is integer-valued. For a distance cell use the positional encoding in §5 and the indicator from (11)–(12). The same table is used with all the chromosome and distance indices.

The proof of the matching hypotheses is combinatorial. Lean does not model the genomes, shortest paths, time bounds, memoization, generating series, or Python code. Running the Lean specifications as naive recursion would repeat subproblems. The paper bounds the algorithms with states collected. The separate [audit program](../audit.py) uses the forward version (15) of (17).

