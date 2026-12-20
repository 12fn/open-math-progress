# Checks and formalization boundary

Run the following from the directory containing this file.

```bash
./verify
```

The complete driver passed here in about 52 seconds. The [wrapper](scope) uses a user systemd scope with `MemoryMax=8G`, CPU affinity 0–3 and a local temporary directory. The [driver](verify) creates a temporary build directory for the two C++ programs. It compares fresh output to both stored certificates. Then [lean/check](lean/check) rebuilds the relevant modules, with outputs in `lean/`. [lean/run](lean/run) takes the Lean toolchain and Mathlib search paths from `FC`, defaulting to `$HOME/lean/formal-conjectures`. The supplied installation uses Lean 4.33.1. The scripts require the installed toolchain and libraries. They do not run a package manager or Lake build.

## Computational checks

* `./verify --counts-only` runs both certificate checks without Lean. The finite enumeration is [enumerate.cpp](enumerate.cpp) with [check.py](check.py). The uniform proof uses [uniform.cpp](uniform.cpp) and [intervals.h](intervals.h). The latter program checks the inequalities itself, with assertions enabled, and writes the integer bounds that must match [bands.txt](bands.txt). Its 298 parameter boxes are independent of the size of the infinite tail of dimensions.
* `./scope ./audit` repeats both checks with undefined-behavior sanitization and changes the integration mesh from 1/400 to 1/800. This passed. At the finer mesh the minimum margin lower bound and maximum gap factor upper bound in units of $2^{-48}$ were 52713580667700 and 260998216965608. The fine run is a robustness check. The coarser mesh already gives rigorous bounds.
* `./scope python3 small.py | cmp - certificate.json` uses the slower Python enumeration, choosing the largest load, with the generating polynomial packed into one integer. Use Bash with `set -o pipefail`. This optional cross-check returned a byte-identical table in about 22 minutes. The C++ computation chooses the smallest load, uses bit sets and computes all coefficients separately.

## Lean

* [KernelBounds.lean](lean/KernelBounds.lean) proves the finite product bounds for $(1-x)e^x$ and the pointwise bound on the squared opposite-sign edge factor. These are used on paper in §§3–4.
* [Norms.lean](lean/Norms.lean), theorem `Gasket.of_norms`, proves the determinant argument of §5 for a real inner product space. Take the weighted $L^2$ space with probability density $W/w$. The formal $Z,P,H$ are $Z/w,H_1/w,H_2/w$. The norm and error hypotheses are the estimates of §§3–4 divided by the appropriate powers of $w_0$. The two strict tests in (9) give the hypotheses `margin` and `gaptest`, since $n_0\le N$ and $R_0=N\lambda/r$. The conclusion `PairEstimate` packages the two identities from (4) and the signed moment estimates.
* [Uniform.lean](lean/Uniform.lean) proves `local_drop` from that package, `start_uniform` by summing ratio drops, and `all_stages` for either this analytic input on every adjacent triple of a positive row or the two starting conditions. It reuses the base allocation, gluing, convergence, strictness and rate modules. See the [base map](base/lean/faithfulness.md) for the recursive definitions. The Lean recursion starts at index zero for graph stage one.
* [Table.lean](lean/Table.lean) is regenerated from the certificate by [bind.py](lean/bind.py) and compared byte for byte. `rows_verified` checks the tabulated inequalities by `decide +kernel`. [FiniteStart.lean](lean/FiniteStart.lean) converts them to the real starting conditions in `small_start`. These instantiate the finite branch of `all_stages`.
* The kernel axiom reports for the checked theorems contain only `propext`, `Classical.choice` and `Quot.sound` or a subset. No extra axioms stand in for the analytic estimates. Those estimates enter as explicit hypotheses.

The complete proof is the [mathematical argument](proof.md) with the two computations. Lean does not verify the graph bijections or that the tabulated rows are the graph counts, the Gaussian integrals, orthogonal coefficient estimates, the integrated sign bounds, the interval program or its enclosures. Those connections are given in the paper proof. The separate [asymptotic result](asymptotic.md) is a paper proof and is not used as an input.

