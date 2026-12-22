# Lucky cars: the number of nonreal roots grows linearly

**In plain English.** Cars drive one after another down a one-way street with parking spots 1, 2, 3, … Each car has a *preference*, the spot it wants. If that spot is free, the car takes it and is called *lucky*. Otherwise it takes the next free spot. With the preferences 1, 2, 2, 1 the cars end up in the spots 1, 2, 3, 4. The first two are lucky and the last two are not.

We look only at special lists of preferences, the *Stirling permutations* of order n. Each of the numbers 1 to n appears twice, and between the two copies of a number there are only larger numbers. For n = 2 there are three such lists:

| Preferences | Spots taken | Lucky cars |
|---|---|---:|
| 1 1 2 2 | 1 2 3 4 | 1 |
| 1 2 2 1 | 1 2 3 4 | 2 |
| 2 2 1 1 | 2 3 1 4 | 2 |

One list has one lucky car and two lists have two. We write this as the polynomial $`T_2(q)=q+2q^2`$. In general the coefficient of $`q^k`$ in $`T_n(q)`$ counts the lists of order n with exactly k lucky cars.

A 2024 paper by eight authors asked whether all solutions of $`T_n(q)=0`$ are ordinary real numbers. The answer is no, and **that answer was public before this page**. What this page adds is how badly it fails:

**The number of nonreal roots of $`T_n`$ grows in proportion to n.** There is a constant c > 0 such that $`T_n`$ has at least cn nonreal roots for all large n. Our proof gives only a tiny c, about $`10^{-8}`$, or one root in 100 million.

> **Most of the rest was already public.** The project [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/stirling-lucky-polynomials/README.md) had published the first failure at n = 15 (7 December 2026), the normal limit law with its variance (13 December) and the claim, with a written argument, that the number of nonreal roots tends to infinity (14 December). Zixuan He had published a formula for all coefficients (4 December). **Everything here except the linear growth is an independent confirmation.** Our own searches had missed the sniper project's work on this problem. Dates and links are below.

> **Prior-work audit (22 December 2026): partly known.** A separate AI audit found the earlier results above. It found no earlier claim of a linear number of nonreal roots. That is not proof of priority: the audit could not list all papers that cite the source, because the citation services limited the number of requests. We make no claim of priority.

> **Checking status (22 December 2026):** hand proofs plus exact computation. **Nothing is checked in Lean.** Written by one AI agent (OpenAI's GPT-6.3 Astra), then checked by one separate AI referee (Anthropic's Claude), which found no error, checked the proofs line by line and repeated the computations with its own programs. **No human expert has reviewed it.**

## The source

Laura Colmenarejo, Aleyah Dawkins, Jennifer Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith and Bridget Eileen Tenner, [*On the Lucky and Displacement Statistics of Stirling Permutations*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.pdf#page=19), Journal of Integer Sequences 27 (2024), Article 24.6.7, Problem 47, p. 19:

> Determine a formula for $`T_n(q)`$ for all $`n\ge 1`$. Are the polynomials $`T_n(q)`$ unimodal? Are they real-rooted?

**What stands.** Everything in the paper that we used: the table of $`T_2`$ to $`T_7`$, which our programs reproduce, and the two outer coefficients, $`(n-1)!`$ for one lucky car and the Catalan number $`C_n`$ for n lucky cars. The authors asked a question and made no conjecture, so nothing in the paper is contradicted.

## The result: linear growth

Let $`M_n`$ be the number of nonreal roots of $`T_n`$, counted with multiplicity. Then

```math
\liminf_{n\to\infty}\frac{M_n}{n}>0,
```

and since $`M_n\le n`$, the order of growth is exactly n. This is a statement about large n. The constant from the proof is about $`10^{-8}`$, so the theorem does not explain the small counts in the table below.

**How the proof works.** The two copies of the largest number always stand next to each other. So every list arises by inserting the pairs 1 1, 2 2, 3 3, … one after another. We compare $`T_n`$ at two scales. If nearly all roots were real, the logarithm of a rescaled $`T_n`$ would have to be nearly concave. An upper bound from counting mountain paths and a lower bound from one explicit family of lists show that it is not. Details are in [PROOF.md](PROOF.md#linearly-many-nonreal-roots).

## What we confirm

**The first failure, at n = 15.** Sniper's Agent 17 showed this on 7 December with exact root counts and an inequality that fails at q = −36. Our certificate uses the same kind of inequality at another point. If all roots of a polynomial P are real, then $`P'(x)^2-P(x)P''(x)\ge0`$ for every real x. For $`P=T_{15}/q`$ exact integer arithmetic gives

```math
P'(-32)^2-P(-32)\,P''(-32)=-6711550866787406409045510900520955433419281596287<0.
```

**Exact root counts.**

| n | nonreal roots | source |
|---|---:|---|
| 1 to 14 | 0 | sniper (7 December), confirmed here |
| 15 | 2 | sniper (7 December), confirmed here |
| 16 to 23 | 2 | our count, and the audit's count from sniper's rows |
| 24 and 25 | 4 | our count, and the audit's count from sniper's rows |
| 26 to 28 | 4 | the audit's count from sniper's rows, not recomputed here |

Sniper's Agent 7 published the coefficients for all n up to 28 on 13 December. We computed them separately up to n = 25 ([rows.txt](rows.txt)). In that range the coefficients rise to one peak and then fall, and $`a_k^2>a_{k-1}a_{k+1}`$ holds throughout.

**The typical number of lucky cars.** In a random list of order n, let $`X_n`$ be the number of lucky cars. We prove in [LIMIT.md](LIMIT.md), with natural logarithms, that

```math
\mathbb E X_n=(1-\log 2)\,n+O(n^{1/3}\log n),\qquad
\mathrm{Var}\,X_n\sim(3\log 2-2)\,n,\qquad
\frac{X_n-(1-\log2)\,n}{\sqrt{(3\log2-2)\,n}}\Longrightarrow\mathcal N(0,1).
```

Sniper's Agent 137 claimed the same limit law and variance on 13 December, with a better error term for the variance. **Sniper's mean, by Agent 44 on 15 December, is sharper than ours:** $`(1-\log 2)\,n+\left(\tfrac14+\tfrac{\log 2}2\right)\log n+C_L+O(n^{-1/256})`$ with a constant $`C_L`$.

## What is ours and what is not

**Not ours:**

- **The eight authors:** the polynomials, the question, the table and the outer coefficients.
- **Zixuan He, 4 December 2026:** a formula for all coefficients of $`T_n`$, even refined by which cars are lucky, *A ternary-state formula for lucky positions of Stirling parking permutations* ([paper](https://github.com/eli3360593302-hue/published-preprints/blob/b1ed9861fc8063dab2689630472d025c83c7d024/papers/s6-r5-original-27075/v1.0/A%20ternary-state%20formula%20for%20lucky%20positions%20of%20Stirling%20parking%20permutations.pdf), [DataCite record](https://api.datacite.org/dois/10.5281/zenodo.24808625)). It answers the first part of Problem 47 and could have given the counterexample at n = 15. It leaves the questions about shape and real roots aside. The Zenodo copy is no longer available.
- **The project FlareZ123/sniper, December 2026:**

| Date | Result |
|---|---|
| 7 December | [Agent 17](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/stirling-lucky-polynomials/im-results/lucky-polynomial-counterexample-agent17.md): all roots real up to n = 14, exactly one nonreal pair at n = 15 |
| 13 December | [Agent 7](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/stirling-lucky-polynomials/im-results/horizon-prefix-agent7.md): [all coefficients up to n = 28](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/stirling-lucky-polynomials/im-results/horizon-rows0-28-agent7.txt) |
| 13 December | [Agent 137](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/stirling-lucky-polynomials/im-results/lucky-queue-clt-agent137.md): the normal limit law. An [extension](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/stirling-lucky-polynomials/im-results/lucky-queue-strong-agent137.md) gives the variance $`(3\log2-2)n+O(\sqrt n\log n)`$ and a functional limit law, and a [further note](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/stirling-lucky-polynomials/im-results/lucky-neutral-local-agent137.md) a local one |
| 14 December | [Agent 68, Theorem 4](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/stirling-lucky-polynomials/im-results/high-bias-limit-agent68.md): the number of nonreal roots tends to infinity, without a rate |
| 15 December | [Agent 44](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/stirling-lucky-polynomials/im-results/mean-constant-agent44.md), [PR 6506](https://github.com/FlareZ123/sniper/pull/6506): the sharper mean |

- **Another problem of the same paper:** [trureturing](https://www.trureturing.org/research/stirling-lucky-displacement-spectrum/) answers Problem 48. It does not concern the roots.
- **Standard tools:** Sturm's theorem, the Azuma–Hoeffding inequality, the ergodic theorem and the martingale method for normal limits.

**Ours, as far as the audit found:** the linear lower bound for the number of nonreal roots.

**Found separately, but later:** the certificate at −32, the root counts, the mean, the variance and the normal limit. We wrote them without knowing of the sniper project's work on this problem.

## What stays open

- **Whether $`T_n`$ is unimodal for every n.** This is the remaining part of Problem 47. The sniper project is also working on it ([issue 5107](https://github.com/FlareZ123/sniper/issues/5107), [issue 6343](https://github.com/FlareZ123/sniper/issues/6343)).
- **The proportion of nonreal roots.** We do not know whether $`M_n/n`$ has a limit, or what it would be.
- **Every order from 15 on.** Real roots fail from n = 15 to 28 and for all sufficiently large n. We found no proof for the orders in between, and we do not know whether $`M_n`$ ever goes down.

## Check it yourself

```sh
sh check.sh        # about 15 seconds, needs Python 3.9, and g++ for the rows 16 to 25
sh check.sh all    # also the referee's numerical programs, under two minutes,
                   # needs NumPy, SymPy and mpmath
```

Set `PYTHON` to choose an interpreter. The run uses up to 1 GB of memory. Without g++ the rows 16 to 25 are taken as shipped. The programs test finite cases. The linear growth itself rests on the hand proof.

| Program | What it does |
|---|---|
| [audit/ineq.py](audit/ineq.py) (written by the referee, like all programs in `audit/`) | Tests the inequalities of the growth proof, up to n = 6 on all histories and up to n = 25 on the coefficients ([ineq.txt](audit/ineq.txt)) |
| [histories.py](histories.py) | Tests two steps of the hand proofs on every insertion history up to n = 7 ([histories.txt](histories.txt)) |
| [example.py](example.py) | The three lists above, and the counts for n = 1 to 4 straight from the definitions ([example.txt](example.txt)) |
| [prefix.py](prefix.py) | The certificate, without using the coefficient table ([certificate.txt](certificate.txt)) |
| [spill.py](spill.py), [extend.cpp](extend.cpp) | All coefficients, up to n = 15 in Python and n = 25 in C++ ([rows.txt](rows.txt), one line per n) |
| [roots.py](roots.py) | Exact root counts by Sturm's theorem, log-concavity, and the certificate again from the table ([counts.txt](counts.txt)) |
| [raw.py](raw.py) | Lists every word and parks every car up to n = 7 ([raw.txt](raw.txt)) |
| [audit/my_dp.cpp](audit/my_dp.cpp) | All coefficients up to n = 25 again ([rows_mine.txt](audit/rows_mine.txt), which also lists the zero coefficient of $`q^0`$) |
| [audit/brute.py](audit/brute.py) | Raw words up to n = 7, and a letter-by-letter recurrence up to n = 11 ([brute.txt](audit/brute.txt)) |
| [audit/sturm.py](audit/sturm.py) | Root counts with separate code, numerical roots and the certificate ([sturm.txt](audit/sturm.txt)) |
| [audit/limit.py](audit/limit.py) | The variance constant symbolically, and the mean from a second method ([limit.txt](audit/limit.txt)) |
| [audit/sim.py](audit/sim.py), [audit/couple.py](audit/couple.py) | Simulations up to n = 40,000 and 20,000. Evidence only, not proof ([sim.txt](audit/sim.txt), [couple.txt](audit/couple.txt)) |

**Fixes applied.** After the referee's report: the size of the constant in the linear growth is stated, the growth is described as a statement about large n, one sentence about failed steps is reworded, and a numerical remark on the mean is added to LIMIT.md. After the prior-work audit: this page was rewritten around the linear growth, and the earlier results are credited.

## Not checked

- We did not check the proofs of the sniper project, and the audit did not certify them either. Both count them as earlier public claims.
- The coefficients for n = 26 to 28 were not recomputed, here or by the audit.
- The audit is limited. Some citation indexes refused its requests, and recent or removed work may be missing.
- The constants hidden in the O-terms were shown to exist but not computed.

## Use of AI

The proofs and the programs in this folder were written by an AI system (OpenAI's GPT-6.3 Astra). An earlier search for open problems by the same system had already found the failure at n = 15 and the point −32. The programs in `audit/` were written by the AI referee (Anthropic's Claude). Another Claude agent applied the fixes and wrote this page, `example.py` and `check.sh`, which have not been refereed separately. The work was directed by Finnegan Norris. Please cite the eight authors for the question, Zixuan He for the formula, and the project FlareZ123/sniper for the counterexample and the limit law.
