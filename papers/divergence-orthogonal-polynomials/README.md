# Data that vary too little: how strong is the evidence?

## In short

Someone claims that a list of numbers comes from a certain random law, for example from counting heads in coin tosses. But the numbers vary **less** than this law allows. How strongly does each number speak against the claim?

The right measure is the **information divergence** (also called relative entropy or Kullback–Leibler divergence). It says how much evidence one observation gives on average. To compute it you must know the true law of the data. Often you know only the average and the variance. So one wants a bound that needs only these two numbers. Such bounds were studied by P. Harremoës and coauthors. **This paper proves some of the bounds that they conjectured, and shows that others are false.**

| Claimed law | Bound from mean and variance | Who |
|---|---|---|
| Binomial (heads in n tosses, any coin) | **true, always** | conjectured in 2020 by P. Harremoës and F. Matúš, who proved it if the mean is an integer; announced without proof in 2022; proof here |
| Poisson (rare events) | true, always | proved in 2016 by P. Harremoës, O. Johnson and I. Kontoyiannis; here without numerical steps |
| Poisson, with higher moments of order k ≥ 3 | **false for each k ≥ 3** | conjectured in 2016 by the same authors; counterexamples here |
| Gamma, density proportional to x^α e^(−x) | **true for α ≥ −4/5, false for α ≤ −0.94** | conjectured for all α > −1 in 2011 by P. Harremoës and C. Vignat, who proved it for α ≥ 13/2 and, with numerical integration, if 2α is an integer; the rest here |
| Gamma, close to the change | true for α ≥ −0.933, false for α ≤ −0.934 (**computer-assisted**) | here |
| Negative binomial with parameter r | true for r ≥ 2; false for some laws with r ≤ 1/4 | here |

![Above: the values of alpha for which the bound was known in 2011, dots at −1/2, 0, 1/2, 1 and so on up to 6, and everything from 13/2 on, and the values proved here, everything from -4/5 on. Below: close to alpha = -1 the bound fails; the best constant in place of 1 rises from 0 to 1 at about alpha = -0.9335](figure/gamma.svg)

The curve is computed numerically and is only an illustration. The coloured bar shows what is proved.

**Status.** Draft, 9 pages. The proofs are by hand, except for the line marked "computer-assisted". The theorem on binomial laws is also proved in Lean 4 ([lean/](lean/)), so a computer has checked every step of that proof. All proofs were found and written by AI sessions. The notes behind the paper were refereed by another AI session, and the text by a further one. No human expert has checked it. Details are [below](#status).

## An example that you can follow

**Ten tosses of a fair coin.** A student has to toss a coin ten times, count the heads, and do this again and again. The number of heads should have mean 5 and variance 10 · ½ · ½ = 2.5. The student hands in only the numbers 4, 5, 6: one quarter fours, one half fives, one quarter sixes. The mean is 5, as it should be. But the variance is only ¼ + ¼ = 0.5.

1. **The exact divergence.** A fair coin gives 4, 5, 6 heads with the probabilities 0.2051, 0.2461, 0.2051. The divergence is, with natural logarithms,

   ¼ · log(0.25/0.2051) + ½ · log(0.5/0.2461) + ¼ · log(0.25/0.2051) = **0.4535**.

   So each number makes the evidence against the honest coin larger by the factor e^0.4535 ≈ 1.57 on average (geometric mean). After 20 numbers this is about 8,700 to 1.

2. **The bound.** Let v be the variance divided by the variance that the law predicts. Here v = 0.5/2.5 = 0.2. The theorem says, for n tosses and the right mean,

   divergence ≥ n/(4(n − 1)) · (1 − v)² = 10/36 · 0.8² = **0.1778**.

   This uses only the mean and the variance. After 20 numbers it guarantees evidence of about 35 to 1 on average, **whatever the true law is**.

3. **When is the bound close?** If v is close to 1, the bound cannot be improved: no larger constant works for all laws. If the student always writes 5, then v = 0, the divergence is 1.4020, and the bound is 0.2778.

Here the mean 5 is an integer, so this case was known. For ten tosses of a coin with p = 0.13 the mean is 1.3. Such cases were open in print.

**An example where such a bound fails.** Take a Poisson law with mean 1/10, and data that are always 2. The divergence is 5.398. The conjectured bound of order 3 would be 24.390. This is impossible. The number 2 is rare, but not rare enough.

## The results

Let Q be a law with mean m, variance σ², skewness γ and kurtosis β. Put z = (x − m)/σ and

K = (z² − γz − 1) / √(β − 1 − γ²).

This is the second orthogonal polynomial of Q, normalised so that K has mean 0 and variance 1 under Q. The bound is

> **D(P‖Q) ≥ (E_P K)² / 2 for every law P with E_P K ≤ 0.**

If P has the same mean as Q, then E_P K ≤ 0 says that the variance of P is at most σ².

1. **Binomial laws:** the bound holds for all n ≥ 2 and 0 < p < 1.
2. **Poisson laws:** the bound holds. For the polynomials of order k ≥ 3 the analogous bound fails for every λ ≤ 1/k²; the constant X = k − 1 is a counterexample.
3. **Gamma laws:** as in the table above.
4. **A criterion for all laws:** the bound holds if β ≥ 2 + (3/2)γ² + γ⁴/16. For symmetric laws with β ≥ 2 it says D ≥ (1 − v)² / (2(β − 1)).
5. **Negative binomial laws:** the bound holds for r ≥ 2. It fails for r ≤ 1/4 and θ = 1/20.

## How the proof works

1. **Turn it around.** The bound for all P is the same as one inequality for Q: the mean of e^(−tK) is at most e^(t²/2) for all t ≥ 0.
2. **One lemma.** Let −l be the least value of K. If l² ≤ 3 and l times the mean of |K| is at most 1, then the inequality holds. The proof uses one tangent line and compares two power series. The number 3 is best possible.
3. **Easy case.** If l ≤ 1, there is nothing more to check. This gives the criterion with skewness and kurtosis.
4. **Binomial laws.** If l > 1, then K has only one negative value, at x = 1 (or at n − 1). Its probability is small enough for the lemma.
5. **Counterexamples.** For Poisson and negative binomial laws a constant X is enough. For Gamma laws the mean of e^(−tK) is estimated from below for one t.
6. **The computer** is needed only for Gamma laws with −0.933 ≤ α < −0.8 and −0.94 < α ≤ −0.934. Where the bound holds, a program covers the range by about 7,800 small boxes and proves the inequality on each. Where it fails, the program finds a counterexample for each of 600 small intervals of α. All rounding is in the safe direction.

**What stays open.** The Gamma laws between −0.934 and −0.933, and whether the answer changes only once there. Negative binomial laws with 1/4 < r < 2, and those with r ≤ 1/4 for other values of θ. The range of λ for which the Poisson bound of order k ≥ 3 holds.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Section 1 has the statements and the earlier work, Section 2 the lemma, Sections 3 to 6 the four families, Section 7 open points, searches and status |
| [check/run.sh](check/run.sh) | Runs everything and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/gamma_cert.cpp](check/gamma_cert.cpp) | The program for the computer-assisted part |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [lean/BinomialDivergence.lean](lean/BinomialDivergence.lean) | The theorem on binomial laws in Lean 4 with Mathlib. [lean/README.md](lean/README.md) explains the statements |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
FC=/path/to/project sh lean/check.sh   # Lean 4.33.1 with a built Mathlib, should end with LEAN CHECK PASSED
cd paper && tectonic -X compile paper.tex
```

The first line needs Python 3.9 or later without packages, and a C++ compiler. The variables `PYTHON` and `CXX` select them. The script

- runs the program for the Gamma laws. **This is part of a proof.** It is rigorous if the functions exp, log, pow and tgamma of the C library have relative errors below 8 · 2^(−52). The output stays the same if 8 is replaced by 100,000;
- tests the other statements: exact arithmetic for 1482 binomial laws, thousands of random laws, and the counterexamples. **These are tests, not proofs;**
- plants false statements, which must be refused. For example it claims the constant 0.51 in place of ½.

If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code.

## Credit and prior work

- **Binomial laws:** P. Harremoës and F. Matúš, *Bounds on the information divergence for hypergeometric distributions*, Kybernetika 56 (2020), 1111–1132, [doi:10.14736/kyb-2020-6-1111](https://doi.org/10.14736/kyb-2020-6-1111), [arXiv:2002.03002](https://arxiv.org/abs/2002.03002). They proved the bound if np is an integer and the moment is not below a fixed limit (Theorem 3.3), with numerical checks for n ≤ 13. They conjectured it without the condition on np (Conjecture 3.4). They also note that it holds for fixed p and all large n.
- **The announcement:** P. Harremoës, *Unnormalized measures in information theory*, [arXiv:2202.02668](https://arxiv.org/abs/2202.02668) (2022), says about normal, Poisson and binomial laws that one may drop the condition that the moment is close to 0 if the order of the polynomial is sufficiently small, "but each case require special techniques and the proofs are computationally involved". The proof is not given there. P. Harremoës, *Probability via expectation measures*, Entropy 27 (2025), 102, [doi:10.3390/e27020102](https://doi.org/10.3390/e27020102), prints the inequality as (126) with a reference to the paper of 2020. It is printed there without a sign condition. So the statement is not ours. We found no published proof.
- **Poisson laws:** P. Harremoës, O. Johnson and I. Kontoyiannis, *Thinning and information projections*, [arXiv:1601.04255](https://arxiv.org/abs/1601.04255) (2016). Theorem 19 is the bound of order 2 for every λ. Conjecture 17 is the statement for all orders. Their Theorem 18, for moments close to 0, is not affected by our counterexamples.
- **Gamma laws:** P. Harremoës and C. Vignat, *Lower bounds on information divergence*, [arXiv:1102.2536](https://arxiv.org/abs/1102.2536) (2011), Conjecture 9 and Theorems 15 and 16. The paper also has a numerical counterexample of order 3 for a Gamma law. So it was known before that such bounds can fail for higher orders.
- **Sampling without replacement:** the bound for hypergeometric laws that follows from the binomial case is not new. It is due to A. J. Stam (1978) and is also in the paper of 2020. See O. Johnson, L. Gavalakis and I. Kontoyiannis, [arXiv:2404.06632](https://arxiv.org/abs/2404.06632) (2024).

**What the searches found.** On 24 December 2026 we searched DataCite, OpenCitations, the web, and public lists of recent proofs made with AI. We found no proof of Conjecture 3.4, no refutation of Conjecture 17, and nothing on Conjecture 9 for the values of α added here. zbMATH, Crossref, GitHub and Google Scholar were not searched. A conference paper of 2008 by the authors of Conjecture 17 was not read. If you know of earlier work, please open an issue.

## Status

- **The proofs were found by one AI session**, which wrote the notes behind the paper.
- **The notes were refereed by another AI session** (also a Claude model) on 24 December 2026. It proved every step again, found the results sound and asked for small fixes, which are included. It had found the lemma, the criterion and the range α ≥ −4/5 independently. The counterexamples for Poisson and negative binomial laws are from this session.
- **When the paper was written,** every step was proved again.
- **For the computer-assisted part** there are three separately written programs, one from each of the first three sessions. They agree. Only the last one is in this repository.
- **The text of the paper was refereed by a further AI session** (also a Claude model) on 24 December 2026. It proved every statement again and found no gap. It asked for corrections of the wording, which are included. With its own programs it checked the conditions for 1435 binomial laws exactly, the counterexamples, and the Gamma laws at 14 single values of α.
- **In Lean:** the whole theorem on binomial laws, for all n ≥ 2 and 0 < p < 1 and every probability vector on {0, …, n}; and that Conjecture 17 fails for k = 3, λ = 1/10. There is no `sorry`, and only the three standard axioms are used. Another AI session compiled the file and compared the statements with the paper. **Not in Lean:** everything else, see [lean/README.md](lean/README.md).
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite the authors of the questions and of the earlier results.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/divergence-orthogonal-polynomials).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
