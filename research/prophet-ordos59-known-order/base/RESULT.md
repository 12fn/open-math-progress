# One Poisson count per block suffices at every capacity

**DONE under [TARGET.md](TARGET.md).** For every $k\ge1$ the weighted Bernoulli infimum against the expected realized prophet satisfies
\[
 \boxed{\displaystyle
 \rho_k=\min_{\mu_1,\ldots,\mu_{k-1}\in[0,\infty]}\frac{B}{D},
 \qquad X_j=\min(k,\operatorname{Pois}(\mu_j)) .}
\]
The counts are independent. With $S_j$ their prefix sums, $T$ is the first $j<k$ with $S_j<j$, default $k$. Here $B=\mathbb E T$, $D=k+1-\mathbb E d_T$ with deterministic $d_j=\mathbb E(k-S_j)^+$ for $j<k$ and $d_k=0$. At $k=1$ the value is $1/2$. For $k\ge2$ the minimizing means are **unique, strictly positive and finite**. In the compact count family of the [supplied reduction](base/proof.md), the minimizing vector of capped laws is unique too. Attainment here concerns the count formula.

## Proof and evaluation

The [paper proof](proof.md) uses the supplied finite Bernoulli reduction. Sections 1–6 establish the new all-capacity comparison. For any $C>1$ append a Poisson continuation to a finite prefix of trials. Keeping the earlier tests fixed, delete the last trial by decreasing its probability to zero. The continuation changes with that probability.

A state-by-state derivative bound fails, as shown in §3. The correct sign holds after averaging. Conditional survival increases with the number of successes. On each diagonal of fixed combined allowance for the two copies, log-concavity turns the surviving weights into sums of interval indicators. The differences then telescope to comparisons between two independent Poisson processes. Iterating the deletion leaves only the Poisson process, whose stopping deadlines are the successive cumulative means. Section 7 gives the equality cases.

The solution can be evaluated by one scalar root. Use $Y=0$ in (2) and solve
\[
                 k+1-kC+U_{k-1}(0)=0,\qquad C>1 .
\]
Then $\rho_k=1/C$ and $\sum_{i\le j}\mu_i=\theta_{k-j}$. Sections 2 and 8 give the recursion and its polynomial implementation. The left side is the exact maximum of $D-CB$. It decreases by at least the increase in $C$.

Section 9 also proves strict positivity of **all** proper prefix derivatives at the sharp Poisson point in the ordered-CDF relaxation, giving strict local minimality. Global exactness for that larger class remains open here.

## Verification

Run from this directory with the supplied Lean 4.33.1 and Mathlib build and Python 3.10+.

```sh
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G ./lean/check.sh
systemd-run --user --scope -q -p MemoryMax=8G python3 -B certify.py
systemd-run --user --scope -q -p MemoryMax=8G python3 -B crosscheck.py
```

All three passed.

* [Lean source](lean/Diagonal.lean) and [scope](lean/README.md) cover the diagonal comparison, prefix laws, weighted sign, differentiation of the trial mixture, endpoint comparison and induction over all finite histories. The proof of the analytic inputs, the first-arrival interpretation, the supplied reduction and the Poisson realization are on paper. There is no end-to-end formalization or external referee report for the new theorem.
* [certify.py](certify.py) checks [thresholds.json](thresholds.json) by directed integer arithmetic. For each entry the certified interval has width $10^{-60}$. The [search](propose.py) is unnecessary for verification. To regenerate into a separate file use the commands below.
* [crosscheck.py](crosscheck.py) uses the same interval primitives with a separate count recursion for $B,D$ and the derivatives. All 1,237 proper prefixes passed. The checker rejected six altered certificates. These checks are supplementary to the all-capacity proof.

| $k$ | Certified lower endpoint truncated to 15 places | Width of displayed enclosure |
|---:|---:|---:|
| 2 | 0.626901281247150 | $10^{-15}$ |
| 3 | 0.685235373087373 | $10^{-15}$ |
| 4 | 0.721574382284182 | $10^{-15}$ |
| 5 | 0.747263005853503 | $10^{-15}$ |
| 10 | 0.814432526359947 | $10^{-15}$ |
| 12 | 0.829222300711295 | $10^{-15}$ |
| 20 | 0.865124155819396 | $10^{-15}$ |
| 32 | 0.891844727276386 | $10^{-15}$ |

```sh
systemd-run --user --scope -q -p MemoryMax=8G python3 -B propose.py 60 2 3 4 5 6 7 8 9 10 11 12 16 20 25 32
systemd-run --user --scope -q -p MemoryMax=8G python3 -B certify.py proposed.json
```

See the prior-work screen (unpublished note) for coverage limits, [patterns](CONJECTURES.md), [checkpoint](CHECKPOINT.md) and [status](ESCALATION.md).
