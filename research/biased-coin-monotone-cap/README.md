# Accidental bias when the coin depends on the imbalance

> **Checking status (22 December 2026):** the bound 2 and the 240-patient counterexample are proved in Lean; the stationary formula, the small-ceiling theorem and the sharpness statements have paper proofs only. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which rederived the proofs, recomputed the numbers with its own code and rebuilt the Lean files. It found no error in the results and asked for corrections to credit and wording, all applied. Re-checked on our other machine by a separate AI session: it rederived the proofs, recomputed the examples exactly with its own code and rebuilt the Lean files, and found no error. It did not open the source papers. **No human expert has reviewed it.**

**The cap $`1+M`$ is false for nondecreasing coins. The bound 2 holds for every coin that never favours the larger group, at every trial length.** The big stick, Chen's design and the adjustable power family all have ceiling $`M=1`$, so for them $`1+M`$ is just this universal bound 2.

## The question

Patients arrive one at a time and each is assigned to one of two groups. When the group sizes differ by $`k`$, the next patient goes to the smaller group with probability $`p_k\ge1/2`$; at balance a fair coin is used. Write $`T_i=\pm1`$ for the assignments, $`C_n`$ for the covariance matrix of the first $`n`$ of them, and $`M=\sup_k(2p_k-1)`$ for the largest bias. Efron measured *accidental bias*, the possible effect of an unmeasured covariate, by the largest eigenvalue $`\lambda_{\max}(C_n)`$.

For a constant coin that maximum is $`2p=1+M`$. This was conjectured by [Markaryan and Rosenberger](https://arxiv.org/abs/1010.0483) and is proved on our [constant-coin page](../efron-biased-coin-accidental-bias/README.md). Does $`\lambda_{\max}(C_n)\le1+M`$ also hold when $`p_k`$ may increase with the imbalance? That question is ours, not theirs. See [proof.md](proof.md), [what Lean checks](lean/README.md) and [earlier work](PRIOR_WORK.md).

## Counterexample

Start at balance. Use a fair sign below imbalance 14, then balance with probability $`101/200`$ at every level from 14 onward. Thus $`M=1/100`$. At $`n=240`$, take 40 coefficients equal to 4, 20 equal to 2, 20 zeros and 160 equal to $`-1`$. The squared norm is 880. Exact integer arithmetic gives
```math
1.010121909524
<\frac{x^\top C_{240}x}{880}
<1.010121909525 .
```
This coin is not exotic. Tossing fairly until the imbalance reaches a threshold and then using a biased coin is the family (4.1) of [Soares and Wu (1983)](https://www2.isye.gatech.edu/~jeffwu/publications/18.pdf#page=11), here with threshold 14 and probability 0.505.

The cap $`1+M`$ is $`1.01`$. [Delayed.monotone_failure](lean/Example.lean) proves an eigenvalue exceeds it directly from the trial law. A second example at $`n=800`$ with threshold 30 uses a contrast of two equal blocks and exceeds 1.01130.

The violation at $`n=240`$ is tiny, about 0.00012, and has no practical weight for a trial of that size. It shows that the inequality is false. The gap is not always tiny: in floating point the largest eigenvalue for the second example is about 1.0179, and with threshold 48, $`M=1/40`$ and $`n=2400`$ it is about 1.057, more than twice the allowed excess of 0.025. The constant $`1/60000`$ in the theorem below is what the short proof gives and is far from sharp.

The failure persists under strictly increasing perturbations. More broadly, for **every sufficiently small positive $`M`$** there is a monotone coin of ceiling $`M`$ with finite-trial maximum at least $`1+1/60000`$. Since the worst case cannot decrease when the ceiling is raised, the same lower bound holds for every $`0<M\le1`$. The proof scales the threshold like $`\sqrt n`$ and takes $`n`$ of order $`M^{-2}`$. The first half of the trial is less likely to see the bias than the second. Opposite block weights turn that difference into excess variance. No bound depending only on $`M`$ and tending to 1 at zero can work.

## What holds

[Inward.cap](lean/Cap.lean) proves $`\lambda_{\max}(C_n)\le2`$ for **every** inward coin, monotone or otherwise. The key facts are nonpositive off-diagonals and nonnegative row sums. There is an exact sum of squares in §1. All vectors are covered. For the big stick, Soares and Wu (1983, §3.3) proposed 2 as the upper bound at every barrier and proved that the asymptotic value is 2, using nonpositive autocovariances. The statement here covers every inward coin and every finite trial started at balance.

For the stationary start write $`c_0=1,\ c_k=c_{k-1}(1-p_k)/p_k`$, stopping at the first barrier. The exact limiting maximum, also for either parity-conditioned stationary start, is
```math
1+R,\quad R=\frac{\sum_{k\ge1}c_{k-1}r_k^2}{\sum_{k\ge1}c_{k-1}},
\qquad r_k=\frac{\sum_{j\ge k}(-1)^{j-k}(c_{j-1}-c_j)}{c_{k-1}} .
```
Sections 2–3 give the proof under finite stationary second moment. This includes all nontrivial monotone rules. For these $`R\le M^2`$, with equality for both counterexamples. If $`\Lambda`$ denotes the supremum over lengths starting at balance, then $`1+R\le\Lambda\le2`$, and $`\Lambda=2`$ exactly when $`R=1`$.

| Design | Exact stationary limit | Sharpness from balance |
|---|---|---|
| Big stick at $`B`$ | 2 | $`\Lambda=2`$, attained at finite length only if $`B=1`$ |
| Chen at $`B\ge2`$, $`1/2<p<1`$ | Formula above with $`c_{k-1}=h^{k-1}`$, $`r_k=m+(1-m)(-h)^{B-k}`$, $`h=(1-p)/p,\ m=2p-1,\ 1\le k\le B`$ | $`\Lambda<2`$ |
| Adjustable, power family $`p_k=k^a/(1+k^a),\ a>0`$ | Formula above with $`c_{k-1}=((k-1)!)^{-a}`$, with a truncation bound in §4 | $`\Lambda<2`$ |

Chen's probability endpoints reduce to big stick. The entirely fair coin has covariance $`I`$. [Chen's design (1999)](https://doi.org/10.1080/15326349908807570) uses a constant $`p`$ below the barrier and certain correction at it. Nondecreasing coins are the *adjustable biased coin designs* of [Baldi Antognini and Giovagnoli (2004)](https://doi.org/10.1111/j.1467-9876.2004.00436.x). The power family in the table is their standard example.

**The stationary limit is not the worst case.** For a trial that starts at balance it is only a lower bound for $`\Lambda`$. The first two patients alone give $`\Lambda\ge 2p_1`$, from the contrast $`(1,-1)/\sqrt2`$, so $`\Lambda\ge\max(2p_1,1+R)`$. For Chen's design with $`B=2,\ p=3/4`$ the stationary limit is $`4/3`$, but the largest eigenvalue is already $`3/2`$ at $`n=2`$. For the power family with $`a=1`$ the stationary limit is about 1.1218, while the largest eigenvalue is about 1.2603 at $`n=20`$ and beyond (floating-point computation). We do not have a formula for $`\Lambda`$ in these two families.

These results concern accidental bias alone. They do not rank the designs, since balance and predictability matter too.

Without monotonicity, 2 is optimal for each fixed positive ceiling. Set bias $`M`$ on odd levels and zero on even levels. At $`M=9/10`$, just 12 assignments and alternating signs give $`97395731/51200000>1.9`$. The true supremum of this example is 2.

## Verification

From this directory, with Lean 4.33.1, a built Mathlib (set `FC` to a checkout of formal-conjectures that contains it) and Python 3, run

~~~bash
bash lean/run.sh
python3 -B check.py
python3 -B witness.py
~~~

The clean Lean build passed. All six axiom reports contain only propext, Classical.choice and Quot.sound. The two independent integer recursions in [check.py](check.py) agree on both monotone examples. [witness.py](witness.py) enumerates all 4,096 nonmonotone paths. The referee's report is in [audit-opus/AUDIT.md](audit-opus/AUDIT.md).

The [constant-coin result](../efron-biased-coin-accidental-bias/README.md), where the maximum is exactly $`2p=1+M`$, is unaffected. For a constant coin the stationary formula gives $`1+(2p-1)^2`$, the value of Efron (1971) and Steele (1980). For the big stick it gives 2, the value of Soares and Wu (1983). Our search of earlier work was incomplete and we make no claim of priority.
