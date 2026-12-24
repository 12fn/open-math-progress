# How often can the death rate of a mixed population fall?

> **Checking status (24 December 2026): AI-generated, read by one AI referee, no human review.** An AI agent (Claude) wrote the [proofs](proof.md). One fresh AI referee (Claude) read them and said "sound with fixes"; the fixes are included. A separate AI audit looked for [prior work](PRIOR_WORK.md). There is no Lean proof. The page has not been re-checked on our other machine yet.

A population is a mix of $`n`$ groups. In each group the death rate grows exponentially with age (Gompertz's law). The frail die earlier, so the survivors are more and more the robust ones. For this reason the death rate of the whole population can fall for a while, although it rises in every group. How often can it fall?

* **All groups climb at the same pace:** at most $`n-1`$ times. For every $`n`$ there are mixtures in which it falls exactly $`n-1`$ times.
* **Two groups climb at different paces:** at most twice, and twice occurs.

**What is known and what is ours.** "At most $`n-1`$" is a short consequence of a published rule about ratios of power series (Z.-X. Mao and J.-F. Tian, [arXiv:2404.18168](https://arxiv.org/abs/2404.18168), rule 2.6; see also I. Pinelis, 2006). We only apply it to this question. The number $`n-1`$ is not ours either: it is reported as a proposal of the paper that asked the question. We did not find the following elsewhere: the examples that reach the bound for every $`n`$, the wider class of baselines below, and the results for different paces.

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open points](CONJECTURES.md) · [referee report](audit/AUDIT.md)

The question is from C. R. Heathcote, B. D. Puza and S. P. Roberts (2009, [doi:10.1111/j.1467-842X.2009.00559.x](https://doi.org/10.1111/j.1467-842X.2009.00559.x)), whose abstract calls the general problem open. **We have read only the abstract of that paper.** A later paper by E. Wrigley-Field (2014) reports its proposal as at most $`k-1`$ intervals of "deceleration" for $`k`$ groups. That word may mean something else there than a falling rate, so we do not compare our results with that paper.

This page is about a mathematical model. It says nothing about real populations, and it gives no medical, demographic or actuarial advice.

## An example

Three groups have shares 10%, 30% and 60% at time 0. Their death rates at time 0 are 0.001, 0.02 and 0.4 per time unit. In every group the rate doubles in every time unit.

![Left: three groups with the same pace; the rate of the whole falls twice. Right: two groups with different paces; the rate of the whole falls twice.](picture.svg)

The left picture shows the rate of the whole population. It turns four times:

| Time | Rate of the whole | Still alive | From here on the rate |
|---|---|---|---|
| 1.586 | 0.4271 | 57.2% | falls |
| 3.414 | 0.1804 | 32.8% | rises |
| 6.006 | 0.4871 | 14.0% | falls |
| 7.665 | 0.2480 | 7.6% | rises for good |

In the first fall the frail group 3 dies out, in the second one group 2. With three groups there cannot be a third fall.

In the right picture there are only two groups, with different paces. Group A has share 80% and starts at rate 0.1, which doubles in every time unit. Group B has share 20% and starts at rate 0.0000005, which grows 16-fold in every time unit. The rate of the whole falls from time 3.691 to 4.548 and again from 6.416 to 6.650. The second fall comes very late: at time 6.416 only about 2 in 100,000 are still alive.

## When does it not fall at all?

These are easy observations once the slope of the mixed rate is written down. In this section all groups have the same pace: the rate of group $`i`$ at age $`x`$ is $`a_ie^{bx}`$.

**Which shares are meant.** The conditions on shares below use weights $`p_i`$, not the shares $`s_i`$ at age 0. The conversion is: $`p_i`$ is proportional to $`s_i\,e^{a_i/b}`$. (In the proofs, $`p_i`$ are the shares at cumulative baseline $`z=0`$. For Gompertz's law that is time minus infinity.) If the rates at age 0 are small compared with $`b`$, the two hardly differ.

**1. Two groups, exact condition.** Let $`\rho=a_2/a_1>1`$ be the ratio of the two rates. The rate never falls, at any time from minus infinity on, exactly when

```math
\frac{p_2a_2}{p_1a_1}\le\exp\Big(\frac{2(\rho+1)}{\rho-1}\Big).
```

So the rate can fall only if the frail group is large enough. For a population that starts at age 0 the condition is still sufficient. The exact version for a start at age 0 is in [Section 4.1 of the proofs](proof.md#41-two-groups).

| Ratio of the rates | No fall as long as $`p_2/p_1`$ is at most | Any number of groups: no fall while the rate of the whole is at most |
|---|---|---|
| 2 | 202 | 8.00 b |
| 5 | 4.02 | 1.25 b |
| 20 | 0.456 | 0.222 b |
| 100 | 0.0769 | 0.0408 b |

(Numbers rounded to three digits.) Two examples with shares 50% and 50% at age 0 and rates that double in every time unit: with rates 0.01 and 0.1 at age 0 there is no fall; the left side is 11.39 and the right side 11.52. With rates 0.01 and 0.2 there is one fall, from time 2.531 to 4.007; here the numbers are 26.31 and 9.12.

No ratio above 1 excludes a fall for all shares. Even two nearly equal groups can give one, but only with extreme shares.

**2. Any number of groups, knowing only the ratio.** Let $`\rho`$ be the largest rate divided by the smallest. Whatever the shares are, there is no fall while the rate of the whole is at most $`4b\rho/(\rho-1)^2`$. That is the last column of the table. There is also a version with time in place of the rate. Neither constant can be improved.

**3. Any number of groups, knowing the shares.** Let group 1 be the most robust, and let $`k=\rho/(\rho-1)`$. If $`\sum_{i\ge2}p_ia_i\le p_1a_1\,k\,e^{1+k}`$, there is no fall. The factor $`k\,e^{1+k}`$ is always more than $`e^2=7.38\ldots`$. For two groups condition 1 is better.

## Other laws than Gompertz

The bound $`n-1`$ holds for every common baseline of a certain class, given in [Theorem B](proof.md#3-theorem-b-common-baseline). Examples:

* **Weibull** with a common shape above 1, where the rate grows like a power of age. Again $`n-1`$ falls occur, for every $`n`$ and every shape above 1. For shape at most 1 the rate of the whole never rises, so it has no turns. There is an exact condition for two groups too (Section 4.1 of the proofs). It may be covered by work of R. Jiang and D. N. P. Murthy (1998), of which we read only the abstract.
* A rate that grows **linearly** with age, in proportion in all groups.
* Gompertz's law **from age 0 on**, and Gompertz's law plus a **constant** that is the same for all groups.

## Different paces, more than two groups

Count turns: a turn is an age at which the rate changes between rising and falling. (Points where the slope is zero without changing sign are not counted.) A rate that starts and ends by rising has two turns for each fall.

* Two groups with different paces have at most 4 turns, and 4 occur.
* For $`n`$ groups, $`4(n-1)`$ turns occur, that is $`2(n-1)`$ falls. This is possible for any given different paces, if starting rates and shares are chosen well.
* **Open:** is $`4(n-1)`$ the maximum for $`n\ge3`$? In computer searches with three groups the maximum found was 8, as this would say ([open points](CONJECTURES.md)). That is evidence, not proof.

## Why it is true

**Same pace, at most $`n-1`$ falls.** Measure time by $`z`$, the cumulative baseline rate. Group $`i`$ has rate $`b\,\theta_iz`$, and $`e^{-\theta_iz}`$ of it is alive. So the rate of the whole is

```math
b\,\frac{\sum_ip_i\theta_ie^{-\theta_iz}}{\frac1z\sum_ip_ie^{-\theta_iz}} .
```

This is a ratio of two Laplace transforms. On top is a measure with a point mass at each $`\theta_i`$. Below, the factor $`1/z`$ smears each point mass into a constant density to the right of it. Now compare the two measures on $`[0,y]`$. The mass on top is constant except for a jump at each $`\theta_i`$, and the mass below grows steadily. So their quotient falls all the time, apart from $`n-1`$ upward jumps at $`\theta_2,\ldots,\theta_n`$.

The counting rule says that such a ratio of transforms has no more turns than the quotient of the masses. The reason is a rule for integrals: if $`F`$ and $`G>0`$ are integrals of $`f`$ and $`g>0`$ from the same starting point, then $`F/G`$ has no more turns than $`f/g`$. Integrate $`N`$ times, rescale, let $`N`$ grow, and the Laplace transforms appear. Large $`z`$ corresponds to small $`y`$, so rises become falls: at most $`n-1`$ falls.

**The bound is reached.** Take $`\theta_i=L^{i}`$ with a large $`L`$ and equal weights. The groups die out one after the other, the frailest first. Each time the rate drops from the level of the dying group to the much lower level of the next one.

**Two groups, different paces.** The two group rates cross once. On each side of the crossing the survivors shift from one group to the other in one direction only, so the log of the ratio of survivors can serve as a clock. In this clock the condition "the rate falls" reads $`\Phi<1`$ for an explicit function $`\Phi`$. It is convex where it matters. So the rate falls on at most one interval on each side.

**Different paces, many falls.** Choose the groups so that the one with the most survivors is, one after the other, number 1, 2, ..., n and then n-1, ..., 1 again. The rate drops at each of the $`2(n-1)`$ changes.

## Run the checks

```
bash verify.sh        # two to five minutes, one job at a time, at most 4 cores, below 3 GB
bash verify.sh full   # longer random runs too, about ten minutes at most
```

They need Python 3.10 or newer with numpy, sympy and mpmath. No network is used. Set `PYTHON` to choose the interpreter. Exit codes: 0 passed, 1 a check failed, 64 unknown argument, 77 a tool is missing.

| File in `checks/` | What it does |
|---|---|
| `check_example.py` | all numbers of this README and of the picture, from the definition; the falls also by interval arithmetic |
| `check_common.py`, `check_def.py` | same pace: bound, examples that reach it, conditions for no fall; two programs without shared code |
| `check_slopes.py`, `check_slopes_def.py` | different paces: identities, inequalities, search; interval arithmetic for 4 turns with two groups and 8 with three |
| `check_thresholds_def.py` | conditions 2 and 3 and the function in the proof for different paces, from the definition |
| `referee_*.py` | eight programs written by the referee session, without the author's code; we added the assertions |

The random tests are floating-point evidence. The proofs do not rest on them. The script also alters statements in eight ways and checks that the programs then fail. Three of these are errors that the referee had planted and that an earlier version of our programs did not notice.
