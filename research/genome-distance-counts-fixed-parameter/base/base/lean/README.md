# What Lean verifies

From the project directory, with the existing Mathlib build and Lean 4.33.1, run

```sh
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 sh lean/run.sh lean/Kernel.lean
```

[Kernel.lean](Kernel.lean) uses integer multivariate polynomials on three variables. All six printed axiom lists contain just `propext`, `Classical.choice` and `Quot.sound`. The runner uses the toolchain pinned by FC and reads its existing dependencies.

## Correspondence with [proof.md](../proof.md)

* `Q_spec` gives \((X_i-X_k)Q_{ik}f=f-f|_{X_i=X_k}\). Existence is proved by polynomial induction. For distinct indices cancellation proves uniqueness. All uses in the operator are at distinct indices.
* `T_R` proves (4) and `T_vals` proves the weighted contraction law on arbitrary lists using (5). In the list recursion `step`, the leading weight \(j(j-1)\) shortens the head and the next term sums its splits with weight \(j\). `merge` joins the head to each later occurrence with coefficient \(4jk\). The final term processes the tail with the head preserved. This accounts for each unordered pair once, including repeated values.
* `compressed` identifies \(k\) iterations of this list rule starting from the function which is 2 on \([1]\) and 0 elsewhere with \(k\) applications of \(T\) to \(R_p\) followed by extraction of minus the \(z\) coefficient. Extraction is implemented by differentiating at the origin.
* `T_mon` and `moment_mon` prove the monomial recurrence (10) and its iteration from degree one. In the inner sums the index is the new exponent of the first variable of the pair, reversing the order of the paper sum. The formal table uses the sums directly. The prefix optimization is justified on paper and compared to the direct sums in Python.
* `count_by_table` states that for every integer-valued function \(D\) satisfying the initial and weighted contraction laws and every list \(p\) of sum \(k+1\), expansion of \(R_p\) tested against table \(k\) at starting exponents \((0,0,0)\) is \(2(k+1)!\,D(p)\). This is (6) with the table explicitly substituted. Lists may contain zero to accommodate the two zero endpoints in (4). For the matching interpretation set \(D=0\) on any such list. The two assumptions follow on paper as explained in §7.

The formal specification `expand` uses distributivity without caching. Executing it literally could take exponential time. The polynomial-time algorithm uses (9)–(11), and the separate single-type check collects like monomials after every multiplication. The genome interpretation, the weighted contraction hypotheses, the marked generating series, the bit bound and distance theorem are proved on paper. Lean does not execute Python or certify its runtime.
