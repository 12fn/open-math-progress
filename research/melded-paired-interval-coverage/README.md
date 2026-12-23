# Does this interval for before-and-after answers cover the truth as often as it says?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Claude) wrote the proofs. One fresh AI referee (also Claude) read every step, wrote separate programs and found no mathematical error. The referee's six corrections, all about wording and disclosure, are applied, but the referee has not read the corrected text or this page. A separate AI audit looked for prior work. **Re-checked on our other machine by a separate AI session** (also Claude): it derived every step again by hand, tested the result with its own programs, and ran all checks. It found no wrong proof step. It showed that our warning about the average of unlike pairs was too weak, and asked for clearer limits; both are corrected. It did not compare the quotations with the papers. **One file has a different history:** [pairs that are not alike](pairs-not-alike.md) was written by the first referee, extended by the second, and checked by further AI sessions. Nothing here is in Lean by us.

The same people answer yes or no twice: before and after something, or by two methods on one sample. We want a range for the change in the share of yes. An *exact* 95 percent interval must contain the truth at least 95 percent of the time, whatever the truth is. Michael P. Fay and Keith Lumbard (2021) proposed such an interval that agrees with the usual exact test. They checked it numerically for up to 100 pairs and wrote that the guarantee is "not yet proven". **The guarantee holds, for every number of pairs and every level.**

**This is a short corollary of a 2026 theorem of Nikos Vlassis and Philip S. Thomas ([arXiv:2607.08415](https://arxiv.org/abs/2607.08415)). The hard step is theirs.** They proved that a test proposed by N. Gaffke in 2005 is valid. What we add is the link: the interval of Fay and Lumbard is Gaffke's interval in disguise, or wider.

**Links:** [proof](proof.md) · [pairs that are not alike](pairs-not-alike.md) · [prior work and credit](PRIOR_WORK.md) · [open points](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

**Not in conflict with Frey and Zhang.** "Melded Confidence Intervals Do Not Provide Guaranteed Coverage" (Jesse Frey and Yimin Zhang, *The American Statistician* 78 (2024), 273–279, [doi:10.1080/00031305.2023.2257253](https://doi.org/10.1080/00031305.2023.2257253)) shows that melded intervals for a difference of population quantiles, from two independent samples, can cover less than claimed. That is a different problem. Our result is only about the paired interval of Fay and Lumbard and says nothing about melding in general. We have read the abstract, not the full text.

## In plain words

Ask 20 people the same question twice. Say 8 change from no to yes, 1 changes from yes to no, and 11 give the same answer both times. The share of yes went up by 7 out of 20, or 35 points. How far could the true change be from that?

| | 95 percent interval for the change |
|---|---|
| Fay and Lumbard | +1.4 to +61.6 points |
| The same without the switch (see below) | +1.6 to +61.6 points |

The exact sign test (also called the exact McNemar test) has two-sided p-value 0.039 here. It rejects "no change" at the 5 percent level, and both intervals leave out zero. The interval was built to agree with the test in this way.

"95 percent" is a promise about the method, not about this one sample. Suppose that in truth 30 percent say yes before and 50 percent after, with 25 percent changing to yes and 5 percent changing to no. Then samples of 20 pairs give a Fay–Lumbard interval that contains the true change with probability 0.987. The question was whether this probability can ever fall below 0.95. It cannot.

The numbers come from [example.py](checks/example.py), in floating point.

## Exact statements

**Model.** There are $`n`$ independent pairs. Each pair changes in favour of one side with probability $`\theta\beta`$, changes the other way with probability $`\theta(1-\beta)`$, and otherwise does not change. The quantity of interest is $`\Delta=\theta(2\beta-1)`$. Observed are $`m`$, the number of pairs that change, and $`x`$, the number of those in favour.

**The interval.** At one-sided level $`\alpha`$ the upper limit $`U`$ is the $`(1-\alpha)`$-quantile of $`T(2B-1)`$, where $`B`$ and $`T`$ are independent,

```math
B\sim\mathrm{Beta}(x+1,m-x),\qquad T\sim\mathrm{Beta}(m+1,n-m),
```

except that $`T\sim\mathrm{Beta}(m,n-m+1)`$ is used when the one-sided sign test rejects $`\beta\ge\frac12`$ at level $`\alpha`$, that is, when $`P(\mathrm{Bin}(m,\frac12)\le x)\le\alpha`$. Here $`\mathrm{Beta}(c,0)`$ means the constant 1. We call this exception *the switch*. The lower limit $`L`$ is the mirror image. The two-sided interval puts $`\alpha/2`$ on each side.

**Theorem 1 (the guarantee).** For every $`n\ge1`$, every $`0<\alpha<1`$ and all $`\theta,\beta\in[0,1]`$,

```math
P(\Delta>U)\le\alpha\qquad\text{and}\qquad P(\Delta<L)\le\alpha .
```

So the two-sided interval at level $`\alpha`$ covers $`\Delta`$ with probability at least $`1-\alpha`$. This is Proposition 1 of Fay and Lumbard.

**Theorem 2 (the switch is not needed).** Always using $`T\sim\mathrm{Beta}(m+1,n-m)`$ also gives a guaranteed limit. It agrees with the same sign test (the upper limit is at most 0 exactly when the test rejects). It is never wider than the published one, and strictly narrower on that side exactly when the one-sided sign test has a p-value below $`\alpha`$.

*This second interval is not new.* It is Gaffke's interval (2005) for the values $`-1`$, 0 and 1. Louis Abraham ([arXiv:2611.29512](https://arxiv.org/abs/2611.29512)) gives it for any known finite set of values, with software. What we add is the comparison with the interval of Fay and Lumbard and with the sign test.

Gaffke's interval is not the shortest valid one. Ming, Ramdas, Shen, Wang and Waudby-Smith ([arXiv:2607.18661](https://arxiv.org/abs/2607.18661)) prove that it can be improved for bounded data in general. Their explicit improvements without added randomness leave our three-valued limits unchanged at the usual levels ([why](PRIOR_WORK.md#gaffkes-statistic)), but an example of theirs shows that the interval used here can be shortened for some outcomes if all pairs follow the same law. A small case shows the room: with two pairs, one change against and none in favour, the upper limit at $`\alpha=0.025`$ is 0.776, but for $`\Delta`$ just above it the error is at most 0.0167. The shorter limits may no longer agree with the sign test.

**Proposition 3 (the one-sided level is sharp).** For every $`n`$ and $`\alpha`$, the largest possible value of $`P(\Delta>U)`$, as a supremum over $`\theta`$ and $`\beta`$, is exactly $`\alpha`$. The same holds without the switch. *Sharp* means that for some parameters the error comes as close to $`\alpha`$ as you like. It does not mean that the interval cannot be shortened. Abraham saw this numerically: "some one-sided coverages are equal to $`1-\alpha/2`$, so the bound cannot be improved in general".

**Pairs that are not alike.** Some people change their answer more easily than others. If the pairs are independent and all share the same difference $`\Delta`$, the guarantee holds even when the chance of changing varies from pair to pair. If the differences $`D_i`$ vary too, the upper limit rarely falls below all of them, and the lower limit rarely lies above all of them:

```math
P(U<\min_iD_i)\le\alpha,\qquad P(L>\max_iD_i)\le\alpha .
```

This is an immediate corollary of the theorem of Vlassis and Thomas in the generality in which they state it. It came from the referee and is in [its own file](pairs-not-alike.md), with an example showing that the one-sided guarantee fails for the *average* of the $`D_i`$, at every level and for every $`n\ge2`$. The excess in that example is small at usual levels (0.0251 instead of 0.025).

## Why it works

Take $`n+1`$ independent waiting times with the same exponential law. Give one to each pair, and keep one spare, which counts in favour. Add up the times in favour, the times against and the rest, and divide by the total. This gives three random shares. The share in favour minus the share against has exactly the law of $`T(2B-1)`$ without the switch. It is also exactly the random quantity behind Gaffke's test for the mean of numbers that are $`-1`$, 0 or 1. So a theorem about Gaffke's test becomes a theorem about this interval.

The switch replaces $`T`$ by a smaller random variable, and only when the test rejects, so when the whole interval lies on one side of zero. It pulls the nearer limit towards zero, which makes the interval wider. So it cannot hurt the guarantee.

What remains is that Gaffke's test is valid. That is the theorem of Vlassis and Thomas. [The proof](proof.md) writes out their argument for our case, so it can be checked without another paper.

## Credit

* **The interval and the question** are from Michael P. Fay and Keith Lumbard, [*Confidence intervals for difference in proportions for matched pairs compatible with exact McNemar's or sign tests*](https://doi.org/10.1002/sim.8829), *Statistics in Medicine* 40(5) (2021), 1147–1159 ([open copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC9447366/)). They write of Proposition 1: "This proposition is not yet proven, but we support it with calculations in Section 4."
* **The hard step** is due to Nikos Vlassis and Philip S. Thomas, who proved that Gaffke's p-value is valid ([arXiv:2607.08415](https://arxiv.org/abs/2607.08415)). Given their theorem, our result is a short corollary.
* **The interval that never switches** is Gaffke's interval (2005) for the values $`-1`$, 0 and 1. Abraham ([arXiv:2611.29512](https://arxiv.org/abs/2611.29512)) gives it for any known finite set of values, with software, and found numerically that its one-sided level is attained in some cases.
* **A formal proof of the hard step.** Alexander Richard Towell has announced a Lean 4 formalization of Gaffke's conjecture ([doi:10.5281/zenodo.24891279](https://doi.org/10.5281/zenodo.24891279), 6 December 2026). We read only its catalogue record and have not run it.
* **Ours, as far as we found:** the link between the paired interval and Gaffke's statistic, and the proofs that follow from it for every $`n`$ and every level.

We found no earlier proof of the proposition and no earlier text linking it to Gaffke's statistic. Our search has gaps, listed in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* The result is about the exact limits as defined in the paper. It does not cover the rounding in the R package exact2x2, which finds them numerically.
* It is not a recommendation of this interval over others. Fay and Lumbard report that Wang's interval (2012) is narrower than theirs in every case at $`n=26`$.
* The pairs must be independent.
* The guarantee is an average over all samples. It does not hold given the number of pairs that change. In the example above the interval covers with probability 0.987 overall, but only 0.83 among samples in which exactly one pair changes (these are 0.7 percent of all samples).
* It is about the exact interval as published, not about mid-p versions.
* It is no advice about patients, trials or treatments.

## Running the checks

From this folder, run `bash verify.sh`. Plain Python 3 is enough for the first four rows and takes about 15 seconds. The rest needs mpmath, numpy and scipy and takes about 75 seconds more. If a package is missing, the script says what it skips. The proof on paper does not depend on any program.

| Command | What it checks |
|---|---|
| `python3 checks/verify_exact.py 16 5` | Theorem 1 through the link, in exact fractions, for every level at once and up to 16 pairs, on a grid of parameters. Also the key lemma on small random cases. Output in [results-exact.txt](checks/results-exact.txt). |
| `python3 checks/example.py` | The example above, from the paper's definition. Output in [example.txt](checks/example.txt). |
| `python3 checks/not_alike.py` | Pairs that are not alike, in exact fractions, up to 12 pairs. |
| `python3 checks/not_alike.py --altered` | The same statement with a wrong beta law. It must be rejected, and is. |
| `python3 checks/verify_definition.py 1 2 3 6 12 26` | From the paper's definition, without the link, at ten levels: the guarantee for both upper limits, and that the one without the switch is never the larger. The lower limits and the agreement with the sign test are not tested here. Needs numpy and scipy. `verify.sh` runs it but does not compare the output with the stored file. Output in [results-definition.txt](checks/results-definition.txt). |
| `ref_definition.py`, `ref_gaffke.py`, `ref_width_n26.py` in `audit-opus/` | The referee's own programs, written without the author's. They need mpmath. Outputs are in the `results-` files next to them. |

`example.py` and `not_alike.py` were written by the AI agent that built this page. The first referee has not read them.
