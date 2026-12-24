# Ratios of power sums: the second conjecture of van de Lune and te Riele

**First, what is not ours.** In 2005 Jan van de Lune and Herman te Riele made two conjectures about sums of powers. **The first one is true, and it was proved by others.** It is question [107534 on MathOverflow](https://mathoverflow.net/questions/107534/is-q-nx-sigma-n1x-sigma-nx-logarithmically-convex-on-mathbfr) (2012) and problem [mo-107534 of *Left to Solve*](https://lefttosolve.com/p/mo-107534). A complete proof, checked in Lean, was sent there by the GitHub user muhuuh on 6 December 2026 ([pull request 217918](https://github.com/lefttosolve2/open-math-agents/pull/217918), merged on 7 December, made with an AI agent). Full credit for the first conjecture belongs to the authors of that proof. **This page is only about the second conjecture and its general form.** On the day this page went public, Valentin Hornung (muhuuh) also published a disproof of the second conjecture for every n, checked in Lean; see [prior work](#prior-work-and-a-second-disproof).

**In short.** Add up the powers of the first n whole numbers:

```math
\sigma_n(s)=1^s+2^s+\dots+n^s .
```

How do such sums change when the exponent s changes? The question is about a special kind of curvature. A positive function q is *log-convex* if its logarithm bends upward. For equally spaced points this means that the product of two outer values is never smaller than the square of the middle one: q(s − 1) · q(s + 1) ≥ q(s)².

- **First conjecture:** $`\sigma_{n+1}/\sigma_n`$ is log-convex for every n. This is true (see above).
- **Second conjecture:** $`\sigma_{n+1}^2/(\sigma_n\sigma_{n+2})`$ is log-convex for every n. **This is not true, for any n.**
- **General form:** the authors continue the pattern, with a number m for the depth (m = 1 and m = 2 are the two conjectures). They found by experiment that it works "save for possibly a 'few' exceptions for small n". **For every m ≥ 2 it fails for infinitely many n.** For even m it fails for every n.

**The reason why experiments suggest the opposite:** the failure begins at large exponents. For m = 2 and n = 1 it begins near s = 6.3, for n = 10 near s = 47.7. The plots in the report that we saw stop at s = 5. In the range of small exponents the pattern looks perfect.

**Two examples you can check by hand (n = 1).**

| s | $`1^s+2^s`$ | $`1^s+2^s+3^s`$ | $`1^s+2^s+3^s+4^s`$ |
|---|---|---|---|
| 6 | 65 | 794 | 4890 |
| 7 | 129 | 2316 | 18700 |
| 8 | 257 | 6818 | 72354 |

*m = 2.* Here q = $`\sigma_2^2/(\sigma_1\sigma_3)`$ with $`\sigma_1=1`$, so

```math
q(6)=\frac{65^2}{794}=\frac{4225}{794},\qquad q(7)=\frac{129^2}{2316}=\frac{5547}{772},\qquad q(8)=\frac{257^2}{6818}=\frac{66049}{6818}.
```

Then q(6) · q(8) = 51.548…, but q(7)² = 51.627… So the function is not log-convex.

*m = 3.* Here q = $`\sigma_2^3\sigma_4/(\sigma_1\sigma_3^3)`$, so

```math
q(6)=\frac{65^3\cdot4890}{794^3},\qquad q(7)=\frac{129^3\cdot18700}{2316^3},\qquad q(8)=\frac{257^3\cdot72354}{6818^3}.
```

In lowest terms these are 671458125/250283092, 371695225/115024912 and 614089850961/158467787716. Then q(6) · q(8) = 10.396…, but q(7)² = 10.442…

> **Checking status (23 December 2026):** short hand proof, with exact computer tests. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound". That session also found that odd m fail, with the example for m = 3 and with the proof for infinitely many n. This proof was worked through again when this page was written. A second separate AI session then read the whole text of this page and checked it with its own programs. It found no error in the proofs and asked for corrections, which are made here. **The corrected sentences have not been checked again.** Nothing on this page is checked in Lean. There has been no peer review, and no human expert has checked it.

### Prior work, and a second disproof

> **A second disproof, on the same day.** Valentin Hornung, *Log-convexity of ratios of power sums: a proof and a disproof of two conjectures of van de Lune and te Riele*, Zenodo, 23 December 2026, [doi 10.5281/zenodo.25571503](https://doi.org/10.5281/zenodo.25571503) (version 1.1.0). By its abstract it proves the first conjecture in a strict form for all real exponents, answers a question of G. Bennett (2007) on averages, and shows that the second conjecture fails for every n; this is checked in Lean. This page was published a few hours earlier on that day. We read only the abstract. It does not mention the general form with m-th differences.
>
> **Prior work (23 December 2026):** we found no earlier source that says that the second conjecture fails. GitHub was searched by name and topic, code and issues, on the same day. The only relevant hit was the proof of the *first* conjecture named above. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Jan van de Lune and Herman J. J. te Riele, [*On some conjectural inequalities and their consequences*](https://ir.cwi.nl/pub/10943/10943D.pdf), CWI report PNA-R0502, May 2005. On p. 14:

> Our second CONJECTURE reads: For any fixed n ∈ ℕ, the function $`\frac{\sigma_{n+1}^2(s)}{\sigma_n(s)\,\sigma_{n+2}(s)}`$ is log−convex in s on all of ℝ.

On pp. 24–25:

> In general we get in the m−th case ( after taking logarithms )
>
> (6.1)   $`f:=f_m:=\log q_m:=\log q_m(s):=-\sum_{i=0}^m(-1)^i\binom mi\log\sigma_{n+i}(s).`$
>
> After performing some experiments we found that all functions f := log q_m(s) are convex in s on all of ℝ indeed, *save* for possibly a " few " exceptions for small n.
>
> Things seem to be OK, though, for m = 1, n ≥ 1 ( = our first Conjecture ), m = 2, n ≥ 1 ( = our second Conjecture ), m = 3, n ≥ 1 ( hence, no exceptions here either ), m = 4, n ≥ 2 […]

(In the report the last part is a table that goes up to m = 18, n ≥ 10.)

The first conjecture is repeated in Juan Arias de Reyna and Jan van de Lune, *A proof of a trigonometric inequality. A glimpse inside the mathematical kitchen*, J. Math. Inequal. 5 (2011), 341–353, on p. 343, where it is stated as shown for 2 ≤ n ≤ 10. That paper does not mention the second conjecture in this place.

**What stands.** The first conjecture, and what the report derives from it. The authors call the general form an observation from experiments, and they suggest to look at other ranges of s as well.

## What is proved

**Theorem 1.** For every even m ≥ 2 and every n ≥ 1, $`f_m''(s)<0`$ for all sufficiently large s. (How large depends on m and n.) So the second conjecture fails for every n.

**Theorem 2.** For every m ≥ 2 there are infinitely many n for which $`f_m`$ is not convex on ℝ.

The proofs are in [PROOF.md](PROOF.md). They need less than two pages.

**Exact failures.** The first whole number s with q(s − 1) · q(s + 1) < q(s)²:

| m | n = 1 | 2 | 3 | 4 | 5 | 10 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | 7 | 12 | 16 | 21 | 26 | 48 | 71 |
| 3 | 6 | 10 | 13 | 17 | 20 | 36 | 52 |
| 4 | 6 | 9 | 12 | 15 | 17 | 30 | 43 |
| 5 | 5 | 9 | 11 | 13 | 16 | 26 | 37 |

## How the proof works

Choose one of the numbers 1, …, n at random, k with probability proportional to $`k^s`$. The second derivative of $`\log\sigma_n(s)`$ is the variance $`V_n(s)`$ of log k. The first conjecture says that $`V_n`$ grows with n. The second one would say that it grows more and more slowly.

- **Even m.** For large s almost all weight lies on the largest number, and $`V_n(s)`$ is about $`\log^2\frac n{n-1}\cdot\bigl(\frac{n-1}n\bigr)^s`$. For large s this is much smaller than the next one, $`V_{n+1}(s)`$. So $`V_n`$ grows faster and faster in n, the opposite of what is needed.
- **All m ≥ 2.** For fixed s > 0 the variances $`V_n(s)`$ converge as n → ∞, so all their differences go to 0. If the m-th differences had the predicted sign from some n on, then so would the differences of order m − 1, and so on down to order 2. But for order 2 the sign is wrong.

## What is not proved

- For odd m ≥ 3: that it fails for *every* n. The exact computation finds a failure for m = 3, 5, 7 and all n ≤ 15.
- Whether $`\sigma_{n+1}^2/(\sigma_n\sigma_{n+2})`$ itself (not its logarithm) is convex.
- **Alzer's inequality.** The authors came to the second conjecture because it would imply an inequality conjectured by H. Alzer. With the conjecture as stated, for all real s, this way is closed. But the report also has a direct argument for large s (pp. 17–22; for n = 3 to 10 it covers all s ≥ 3.7). So log-convexity for small s alone could still be enough, and the failures found here begin later, at s near 6.3. We did not study this, and we say nothing about the inequality itself.

## What was known, and by whom

- **van de Lune and te Riele (2005):** the question, both conjectures, the general form and the experiments.
- **The first conjecture:** Arias de Reyna and van de Lune state it for 2 ≤ n ≤ 10 (2011). On MathOverflow the user fedja posted the main part of an argument for large exponents (January 2021). In the copy that we read it ends with "To be continued". The complete proof is the one by the user muhuuh at *Left to Solve*, mo-107534 (pull request 217918).
- The formula with the variance is standard and is used in the MathOverflow answer too.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) checks the two examples with exact fractions and finds the smallest whole number s with a failure for m = 2 and n ≤ 40, and for m = 3 to 7 and n ≤ 15 ([check.out](check.out)). The programs test finitely many cases. The theorems rest on the proof.

## Not checked

- The Lean proof of the first conjecture was not opened. We take its existence and its date from the record of the search.
- The formulas on pp. 14, 24 and 25 of the report were compared with the page images.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite van de Lune and te Riele for the conjectures, and the authors of mo-107534 for the first one.
