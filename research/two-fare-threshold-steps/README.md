# When should you stop selling cheap seats?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** The proofs were written by an AI agent (Claude) and read line by line by two fresh AI referees (Claude). They are the same model family as the author, so they are not vendor-independent. The version for several fares was itself written by an AI referee and then read by two further ones. **There is no Lean formalisation.**

**With two fares, the best rule for closing the cheap fare settles to steps of fixed length $`\log(1+\lambda_2/\lambda_1)/\lambda_2`$, whatever the prices.** Here $`\lambda_1`$ is the arrival rate of customers for the high fare and $`\lambda_2`$ the rate for the low fare. This proves two conjectures. D. J. Hodge conjectured in 2008 that the steps settle to a fixed length. D. Banerjee, A. L. Erera and A. Toriello added in 2025 that the length does not depend on the prices.

**We have not read Hodge's thesis, and it may contain the value of the limit.** We know it only through the 2025 paper. So we do not call the constant new. It is also a familiar number in statistics: $`\lambda_2/\log(1+\lambda_2/\lambda_1)`$ is the usual reference value of the Poisson CUSUM chart. What is proved here is that the best rule follows it.

**Links:** [proof for two fares](proof.md) · [any number of fares](several-fares.md) · [prior work and credit](PRIOR_WORK.md) · [open points](CONJECTURES.md) · [referee reports](audit/README.md)

## In plain words

A flight has a fixed number of seats and leaves at a fixed time. Two kinds of customers arrive at random, each kind at a constant rate. Some pay a high fare, the others a low one. Each wants one seat. Unsold seats are worth nothing at the end.

When a customer for the low fare arrives, you may say no and keep the seat. With many seats and little time left, you should sell. With few seats and much time left, you should wait for a better customer. The best rule is known to be a threshold: sell a cheap seat only if more than a certain number of seats is left. This number depends on the time that remains.

So let $`T_n`$ be the time before departure at which the rule changes for $`n`$ seats. With $`n`$ seats left, cheap seats are sold if and only if the remaining time is at most $`T_n`$. The question is how $`T_n`$ grows with $`n`$. The *step* is $`T_{n+1}-T_n`$, the extra time that one more seat is good for.

**An example.** Let both rates be 1, so one customer of each kind arrives per unit of time on average. The limit is $`\log 2=0.693147\ldots`$

| seats $`n`$ | step $`T_n-T_{n-1}`$, prices 2 and 1 | step $`T_n-T_{n-1}`$, prices 10 and 1 |
|---|---|---|
| 25 | 0.696217 | 0.664620 |
| 100 | 0.693678 | 0.688365 |
| 400 | 0.693203 | 0.692657 |
| 1600 | 0.693151 | 0.693111 |

The authors of the 2025 paper saw steps of "approximately 0.69" in their own computations, and a slope of "approximately 1.44" seats per unit of time. The exact slope is $`1/\log2=1.4427`$.

**What the prices do change.** The threshold is a straight line up to a bounded error. The prices do not turn the line, they shift it. In the example with prices 2 and 1, $`T_n`$ is close to $`n\log2+0.21`$. With prices 10 and 1 it is close to $`n\log2-4.06`$. A larger gap between the prices makes you more careful, by a fixed amount of time.

## Exact statements

The rates $`\lambda_1,\lambda_2>0`$ are constant, the prices satisfy $`p_1>p_2>0`$, and

```math
\delta=\frac{\log(1+\lambda_2/\lambda_1)}{\lambda_2} .
```

**Theorem 1.** $`T_{n+1}-T_n\to\delta`$, and $`T_n-\delta n`$ stays bounded.

**Theorem 2.** $`T_n-\delta n`$ converges to a finite offset $`x_\infty`$. There is a formula for it, but it is *not a closed form*. It uses two weighted sums (moments) of the solution, in the limit of long times.

**Theorem 3.** The offset depends on the prices only through $`p_1/p_2`$. It is a continuous and strictly decreasing function of this ratio, and it takes every real value exactly once.

Theorem 1 settles both conjectures in the form printed in the 2025 paper:

> Hodge (2008) conjectures that θ(t) behaves linearly (that is, the function's step widths converge to a finite positive constant) as t → ∞ (p. 2)

> as t → ∞, the step widths of the optimal threshold function θ(t) converge to a finite positive constant that depends on λ1 and λ2 but not on p1 or p2 (assuming p1 > p2 > 0) (pp. 18–19)

In both, $`t`$ is the time that remains, and $`\theta(t)`$ is the number of $`n\ge1`$ with $`T_n<t`$.

**Does this contradict the simulations in the paper?** No. The authors also look for the best *straight line through the origin* for a horizon of 1000 time units. Its slope does depend on the prices: with $`p_1=2`$ they found 1.78 for $`p_2=0.1`$ and 1.17 for $`p_2=1.9`$. That is a different quantity. The optimal threshold is not a line through the origin. It has an offset, and the offset depends on the prices.

## Any number of fares

*Status of this part: written by an AI referee of the proof above, then read line by line by two further AI referees. No human review. No Lean.*

The 2025 paper prints its conjecture for two fares only, so this is an extension, not the authors' conjecture. Let the fares be $`p_1>\dots>p_k`$ with rates $`\lambda_1,\dots,\lambda_k`$, and $`L_j=\lambda_1+\dots+\lambda_j`$. Each fare $`j\ge2`$ has its own threshold times $`T^j_n`$.

**Theorem E.** For $`2\le j\le k`$, the steps $`T^j_{n+1}-T^j_n`$ converge to $`\delta_j=\log(L_j/L_{j-1})/\lambda_j`$, and $`T^j_n-\delta_jn`$ stays bounded.

**The convergence is not uniform in the prices.** If two fares are nearly equal, both first show the step that belongs to one merged fare. Take rates 1, 2, 2 and prices 4, $`2+10^{-12}`$, 2. At $`n=50`$ both steps are 0.4027, close to the merged value $`\log(5)/4=0.4024`$. The true limits are 0.5493 and 0.2554. At $`n=1000`$ the steps are within 0.0017 of them.

## Why it works

Let $`u_n(t)`$ be the price $`p_2`$ minus the value of the $`n`$-th seat with time $`t`$ to go. The cheap fare is accepted as long as $`u_n(t)\ge0`$. On each side of the threshold, $`u`$ solves a simple linear equation, with rate $`\lambda_1+\lambda_2`$ on one side and $`\lambda_1`$ on the other. The threshold is a front that moves through the seat numbers. The solution decays at the same exponential rate on both sides only if the front has speed $`\lambda_2/\log(1+\lambda_2/\lambda_1)`$.

*Bounded error.* We write down explicit functions above and below $`u`$ that move with exactly this speed. They enclose every $`T_n`$ between two parallel lines.

*Steps.* Rescale around the front and take limits for large $`n`$. The possible limits form a compact family. Slide one of them over a shifted copy of itself until they touch. They must then be equal, and this forces the step to be $`\delta`$.

*Offset.* Far from the front the solution looks like heat flow that leaks out at a boundary. Two moments measure its size on the two sides. Their ratio converges and fixes the offset.

## Numbers, and which program gives them

The table shows $`n^2(T_n-T_{n-1}-\delta)`$ and, in the last two columns, $`T_n-\delta n`$. No theorem uses these numbers.

| $`\lambda_1,\lambda_2,p_1,p_2`$ | $`n=100`$ | $`n=400`$ | $`n=1600`$ | $`n=6400`$ | offset, $`n=400`$ | offset, $`n=6400`$ |
|---|---|---|---|---|---|---|
| 1, 1, 2, 1 | 5.313 | 8.894 | 10.69 | 11.26 | 0.18859 | 0.21196 |
| 1, 1, 10, 1 | −47.82 | −78.39 | −93.39 | −98.14 | −3.83648 | −4.04129 |
| 1, 1, 1001, 1 | −178.2 | −297.2 | −356.6 | −375.6 | −11.20261 | −11.98261 |
| 1, 3, 2, 1 | 1.452 | 1.744 | 1.837 | not run | 0.12190 | not run |

* **Program A** (`checks/gauge_dp.cpp`, long double) gives every entry.
* **Program B** (`checks/dp_exact.py`, 320 bits) starts from the definition. It confirms all entries up to $`n=400`$, and row 1 at $`n=1600`$.
* **Referee 1's own program** (`audit/proof/ref_dp2.cpp`) confirms the entries up to $`n=400`$ that it recomputed, in all four rows, and rows 2 and 3 at $`n=1600`$.
* **Referee 3's own program** (`audit/other-machine/dp.py`) confirms rows 1 and 2 at $`n=100`$ and $`400`$, and row 4 at $`n=100`$.
* **One program only:** the whole column $`n=6400`$, its offsets, and row 4 at $`n=1600`$.

The offsets 0.21 and −4.06 in the example are extrapolated. Referees 1 and 3 found them both from $`T_n-\delta n`$ and from the formula of Theorem 2, up to 0.02. The numbers for nearly equal fares at $`n=50`$ come from referee 2's program and from `checks/statement.py`, which uses the solver of referee 3. Those at $`n=1000`$ come from referee 2's program only.

## Credit

* **The conjecture that the steps converge** is due to D. J. Hodge (PhD thesis, University of Cambridge, 2008). We know this through Banerjee, Erera and Toriello. We could not consult the thesis, and it may contain the value of the limit.
* **The conjecture that the limit does not depend on the prices** is due to Dipayan Banerjee, Alan L. Erera and Alejandro Toriello, [*Operations Research Letters* 59 (2025), 107245](https://doi.org/10.1016/j.orl.2025.107245), [arXiv:2403.11443](https://arxiv.org/abs/2403.11443).
* **That the best rule is a threshold rule** is due independently to Feng and Xiao (2001), Liang (1999) and Zhao (1999), as the 2025 paper says.
* **The number itself** is known in statistics. It is the slope of the zero line of the likelihood ratio between the Poisson rates $`\lambda_1`$ and $`\lambda_1+\lambda_2`$, and the usual reference value of the Poisson CUSUM chart (Lucas 1985).
* **It also fits a formula of Hodge** that the 2025 paper quotes as Theorem 12: at this slope the quantity $`\kappa`$ there equals $`\lambda_2`$.

We found no earlier proof in the sources we could search. That search did not include the thesis. We do not claim to be first. References and gaps are in [PRIOR_WORK.md](PRIOR_WORK.md).

**Who did what.** An AI agent (Claude) wrote the proofs. Two fresh AI referees (Claude) read each of the two proof files line by line, one of them on our other machine with programs of its own. The file on several fares was written by the first referee of the two-fare proof, and then read by two further ones. A separate AI audit looked for prior work. The AI agent that built this page rewrote the proofs in this format and checked the steps of [several-fares.md](several-fares.md) again. The referees have not read the rewritten text. No human has read any of it.

## Limits

* Arrival rates are constant, each customer wants one seat, unsold seats are worth nothing, and nobody cancels.
* The offset results are for two fares only.
* The proof gives no speed of convergence. The numbers suggest an error of order $`1/n^2`$ for the steps, see [CONJECTURES.md](CONJECTURES.md).
* The approach is slow for extreme price ratios, and when low-fare customers are rare.
* This is mathematics about a simple model, not advice for pricing.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 with `numpy` and `mpmath`, and `g++`, but no network. It takes about four minutes on one core and less than 1 GB of memory. One small check also needs `scipy` and is skipped, with a message, if that is missing. Set `PYTHON` to choose the interpreter. `bash verify.sh full` runs the same checks and then larger sizes, up to $`n=400`$, and takes about ten minutes.

| Command | What it checks |
|---|---|
| `checks/statement.py` | The limits and the offset formula against computed steps, for five sets of rates and prices with two fares and two sets with more. Also the example of nearly equal fares. |
| `checks/statement.py NAME` | Four altered statements, which must be rejected: rates swapped in the limit, the limit moved by 0.001, a factor 2 missing in the offset formula, and a wrong limit for a third fare. |
| `checks/check_proof.py quick` | Identities, lemmas and inequalities of Section 2 of the proof against program B, for nine sets of rates and prices. |
| `checks/check_limits.py 100` | The formulas of Sections 5 and 6 of the proof, and program A against program B. |
| `checks/several_fares_check.py` | Three examples with three fares by a second method. |
| `checks/long_check_B.py 1600` | Program B at $`n=1600`$ for row 1. Not part of `verify.sh`. Its output is `checks/output/long_check_B.txt`. |

The programs that need `gauge_dp` find it through the variable `GAUGE_DP`, which `verify.sh` sets. To repeat a row of the table, compile `checks/gauge_dp.cpp` and run for example `./gauge_dp 1 3 2 1 1600`. The columns are $`n`$, $`T_n`$, $`T_n-\delta n`$, $`T_n-T_{n-1}`$ and the two moments.

**What the programs do not check.** They test finitely many cases and prove nothing. The limit lemmas (3.1, 4.2, 5.1, 6.1, 6.2) were checked by hand only. In some of the nine sets the explicit bounding functions are too large to evaluate. There only their conclusion was tested: one of the two functions in four sets, both in two sets, none in three. One constant in the bounded error, $`\sigma_0`$, is proved positive but was computed only over sampled values.
