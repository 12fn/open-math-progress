# Effective sharp prophet inequalities for arbitrary laws

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: a clean Lean rebuild (16 results, standard axioms only), and its own exact-arithmetic tests of every error identity on about 840 random general-law lists (capacities 1–4). Not checked by any human.

**What this is, and prior work (21 December 2026).** An **effective approximation scheme**, not a formula. For every k it computes the fixed-order k-unit prophet constant r_k against the realized top-k sum, for arbitrary independent nonnegative laws (atoms and unbounded tails included), to any additive ε, with an explicit horizon B = 1 + ⌊16(k+m)/ε⌋. **[Jiang, Ma and Zhang (arXiv:2205.00588)](https://arxiv.org/abs/2205.00588) already characterize the exact worst ratio at each fixed horizon**, so computability at a fixed horizon follows from their work. New here is the explicit all-horizon reduction with proved error terms. The scheme is impractical (the grid is astronomically large). It does **not** show that the weighted-Bernoulli formula of our [all-k result](../prophet-all-capacities-weighted-bernoulli/README.md) equals r_k for k ≥ 4; that is proved only for k ≤ 3. An independent [Opus referee](audit-opus/AUDIT.md) checked every error term, and ran its own exact dynamic program on 500 random general laws with no violation. Lean covers 16 isolated lemmas; the reduction is a paper proof. Unpublished.

**DONE under [TARGET.md](TARGET.md).** For every integer $k\ge1$, take optimal online selection in known fixed order against the expected sum of the best $k$ realized offers. The [paper proof](proof.md) establishes the requested bound and rational witness algorithm for independent nonnegative integrable laws, including atoms and unbounded tails.

For $`0<\epsilon\le1`$ rational, put
```math
m=\min\{d\ge0\text{ integer}:2^{-d}\le\epsilon/8\},\quad
B=1+\lfloor16(k+m)/\epsilon\rfloor,\quad s_*=\max(k,2).
```
The bounds compare as follows.
```math
0\le r_{k,H,k+2}-r_k\le r_{k,B,s_*}-r_k\le3\epsilon/8.
```
Here $H$ is exactly the horizon in the target. At **every** horizon $h\ge1$, restricting support to $`s_*`$ leaves the infimum unchanged.

## How to compute the constant

* [§2](proof.md#2-a-uniform-reduction-of-length) cuts low values and keeps only the first positive in each short block. Zeroing a competitor gives the collision estimate even with atoms.
* [§§3–4](proof.md#3-moving-all-excess-to-one-final-offer) normalize the one-place optimum to one and move all excess above the one-place continuation thresholds into a single terminal prize. This preserves every initial online capacity value. The other offers can be rounded to continuation thresholds. Equation (9) gives an exact minimum over $h-1$ probability rows with $k-1$ free coordinates each. The minimum uses the limit as the terminal prize grows. For $h>k$ no actual finite list attains the infimum. At $h=k+1$ the infimum is $k/(k+1)$.
* [§5](proof.md#5-a-terminating-algorithm-with-rational-witnesses) rounds all cumulative probabilities upwards. This increases the ordinary offers under a coupling and costs at most $k(h-1)/M$ in online value for mesh $1/M$. The resulting rational enclosure has width at most $7\epsilon/8$. The finite rational witness has ratio exactly the upper endpoint. The search requires neither real quantifier elimination nor a tail oracle.

## Running and checking

Use Python 3.10+ with the standard library. All paths below are relative to this directory except the supplied Lean environment.

```sh
python3 -B solver.py 1 --eps 1/100
python3 -B solver.py 4 --eps 1/3
python3 -B solver.py 3 --grid 4 3 100
python3 -B solver.py 5 --parameters 1/10
systemd-run --user --scope -q -p MemoryMax=8G -p CPUQuota=400% ./check.sh
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G ./lean/check.sh
```

[solver.py](solver.py) takes capacity followed by `--eps` and a positive rational. It prints the two endpoints and each independent law in chronological order as `value@probability`. The first example gives $[1/2,400/799]$. The second gives $[1/2,3001344/3807905]$ with 13 offers. These examples use the proved shortcut in §6. The option `--grid h M J` instead bounds the **fixed-horizon** infimum. The example has grid minimum $3/4$. The upper endpoint uses a genuine finite terminal prize.

**Practical limitation.** Use `--parameters` to see the sizes without starting a search. The full search examines $\binom{M+k-1}{k-1}^{B-1}$ arrays. For $k=5$, $\epsilon=1/10$, already $B=1921$ and $M=384000$. The algorithm proves computability. A general high-precision run can be infeasible.

## Verification and limits

* [Lean 4.33.1 checks](lean/README.md) cover 16 results, including the integral Bellman and prophet comparisons, block simulation, lower tail, collision estimate, grid stability and quotient bounds. The full theorem is a paper proof. The kernel checks verify parts of the argument. No independent external review is claimed.
* [Exact tests](verify.py) passed in four suites. They include 60 shortening tests, 336 projections through capacity seven, 1,912 arrays in eight grids with direct history evaluation, five shortcut runs, a full unrestricted grid run at capacity one and 1,065 comparisons with Bernoulli splitting through capacity three. Negative controls cover the fourth-marginal failure, using a block maximum online and dropping every cutoff tie. I also reran the [supplied finite three-choice checker](base/base/check_finite.py) on its [certificate](base/base/finite.json).
* The prior-work check (unpublished note) found no matching settlement within its access limits. This result does not establish equality with the weighted Bernoulli constants above three places or cover hidden order for general laws. See [conjectures](CONJECTURES.md), [checkpoint](CHECKPOINT.md) and [escalation](ESCALATION.md).
