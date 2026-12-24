# How far from its mean can a sum of many small symmetric effects be?

## In short

**Chebyshev's inequality** is one of the oldest rules of probability. If a quantity has standard deviation 1, then it is at least c standard deviations away from its mean with probability at most 1/c². This holds for every law. For c = 2 it gives 25 percent.

**The worst case is very special.** For c > 1, Chebyshev's bound is reached only by a quantity with three values: −c, 0 and c. A quantity that is a sum of many small independent effects cannot be like that. Think of something that gets a random push now and then. It can still jump, but it can also jump twice, or jump up and down again. So a better bound must hold. Which one?

**P. J. Bickel and A. M. Krieger found the likely answer in 1992, for symmetric laws.** They conjectured the exact worst case. They could prove a local version, for c at least 0.924: a small step from this case towards any other law of the same kind makes the probability smaller. **Here we prove the conjecture, for every c > 0.**

| at least c standard deviations | c = 1 | c = 2 | c = 3 |
|---|---|---|---|
| Chebyshev, any law | 100 % | 25.0 % | 11.1 % |
| **symmetric, sum of many small independent effects** | **53.4 %** | **20.9 %** | **10.2 %** |
| normal law (bell curve) | 31.7 % | 4.6 % | 0.27 % |

The numbers in the middle row cannot be improved. **So for small c the gain is large, and for large c it is small.** The bound for the bell curve is much smaller, but it may be used only if the law really is close to a bell curve. "A sum of many small independent effects" alone does not give that: the effects may be rare and not small when they happen.

![Three curves for c from 0.5 to 4. Chebyshev's bound is on top, the bound of the theorem in the middle, and the normal law at the bottom. For large c the upper two curves come together](figure/bound.svg)

**Which law is the worst case, and why?** Count two kinds of rare events, "up" and "down", that happen independently and equally often, as in a Poisson process. Each "up" adds c, each "down" subtracts c. The rate is such that the standard deviation is 1. *All jumps have exactly the size c.* A smaller jump would not reach the distance c at once. A larger jump would use up more of the variance than needed. The price compared with Chebyshev: sometimes one "up" and one "down" cancel each other.

**Status.** Draft, 10 pages. **The proof is computer-assisted for c ≥ 1/20.** The claim is reduced by hand to an inequality with three numbers, and a program checks it with safe rounding on millions of small boxes. Two programs without common code did this. For c ≤ 1/20 the proof is by hand. Everything was found and written by AI sessions. No human expert has checked it. Details are [below](#status).

## The result

A random variable L is *infinitely divisible* if for every n it has the law of a sum of n independent variables with the same law. This is the exact meaning of "many small independent effects".

**Theorem** (computer-assisted for c ≥ 1/20). Let c > 0. Let L be symmetric and infinitely divisible with variance 1. Then

> P(|L| ≥ c) ≤ 1 − e^(−1/c²) · I₀(1/c²), where I₀(x) = 1 + (x/2)² + (x/2)⁴/(2!)² + (x/2)⁶/(3!)² + …

Equality holds only for L = c·(Z₁ − Z₂), where Z₁ and Z₂ are independent Poisson variables with mean 1/(2c²).

**For sums.** Let X₁, …, X_n be independent and symmetric with variance 1. The largest possible probability of |X₁ + … + X_n| ≥ c√n is at least this number for every n, and it converges to it as n grows. The upper half of this statement is an argument of Bickel and Krieger.

**What does this add at c = 1?** For c = 1 the number is 1 − 0.46576. J. Zhang, Z.-C. Hu and W. Sun found 0.46576 as the smallest probability within one standard deviation for the family Z₁ − Z₂. The theorem says that no other *symmetric* infinitely divisible law has less. Without symmetry this is false, as S. Kang showed.

## How the proof works

1. **A test function.** Measure in units of c. We look for a function h that is at most 1 between −1 and 1, and at most 0 outside. Then P(|L| < 1) is at least the mean of h(L). In the worst case L is an integer. So we want h(0) = 1 and h(k) = 0 for all other integers k. Then nothing is lost there.
2. **Waves.** We write h as a mixture of cosine waves. The mean of cos(tL) is e^(−ψ(t)), and ψ depends on the jumps of L in a simple, linear way.
3. **Tangent and Jensen.** Where a wave has positive weight, we replace the exponential function by its tangent. Where the weight is negative, we use that an average of exponentials is at least the exponential of the average. After that it is enough to look at *one* jump size.
4. **Three numbers instead of all laws.** What remains is an inequality with three numbers: 1/c², the size y of the large jumps, and the part α of the variance that comes from small jumps. It is an equality exactly at the conjectured worst case.
5. **The rest is a finite check** for c ≥ 1/20, and an estimate by hand for c ≤ 1/20.

| part | how it is proved | checked |
|---|---|---|
| the reduction to three numbers, all c | by hand | by three readers |
| c ≥ 1 (Bickel and Krieger assume this for their examples) | by program, three numbers | by two programs |
| 0.577 ≤ c ≤ 1 | by program, three numbers | by two programs |
| 1/20 ≤ c ≤ 0.577 | by program, two numbers | by two programs |
| c ≤ 1/20 | by hand | by two readers |

The two programs have no common code. The readers are AI sessions, not human experts.

## What you have to trust

- **The reduction by hand** (steps 1 to 4). Both programs use it.
- **That the programs compute what the paper says.** Their word "PROVED" alone is weak evidence. We planted 15 errors, and with most of them the programs still said "PROVED" on the ranges that we tried. A comparison with values that are computed in another way notices 14 of the 15. One is noticed by nobody: a range that is left out. The AI session that refereed this text planted six more errors. The comparison noticed the two that change a computed value. Nobody noticed the other four: two ranges that were left out, and two safety margins that were too small. So the comparison finds wrong values, but not missing ranges. For those there is only reading and the second program.
- **The second program** is the main safeguard. An AI session that refereed the first one wrote it. It has other formulas, another way of rounding and its own exponential function, sine and cosine. It proves the whole range c ≥ 1/20 again.
- The compiler and the processor. For the first programs also the C library (the error of exp, sin and cos has to be below four units in the last place) and a few allowances for rounding that were estimated by hand. The second program does not need these two.

There is no formal proof (Lean or similar).

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper. **Start here.** Section 1 has the statement and the idea, Sections 2 to 7 the proof, Section 8 the computation and what has to be trusted, Section 9 remarks, searches and status, Appendix A the proof for c ≤ 1/20 |
| [check/run.sh](check/run.sh) | Runs everything |
| [check/small.cpp](check/small.cpp), [check/cells.h](check/cells.h) | The inequality for c ≥ 0.577, and the parameters |
| [check/large.cpp](check/large.cpp) | The inequality for 1/20 ≤ c ≤ 0.577 |
| [check/testfn.cpp](check/testfn.cpp) | The test function h for c ≥ 0.577 |
| [check/hand.cpp](check/hand.cpp) | Recomputes the constants of the proof for c ≤ 1/20. The proof does not need it |
| [check/iv.h](check/iv.h) | Interval arithmetic |
| [check/check.py](check/check.py) | Tests with separate formulas |
| [check/second/](check/second/) | The second program |
| [check/logs/full.log](check/logs/full.log) | Output of the full run |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh         # c >= 1, about two minutes, should end with ALL CHECKS PASS
sh check/run.sh full    # c >= 1/20, about 14 minutes
cd paper && tectonic -X compile paper.tex
```

You need Python 3.9 or later without packages, and a C++17 compiler on an x86-64 processor. **The second program needs AVX-512.** On other processors the script prints NOT RUN for it and goes on with the rest. The last line then says that the second program was not run. The variables `PYTHON` and `CXX` select the programs. The script

- recomputes the constants of the proof for c ≤ 1/20;
- compares the programs with separate formulas, and tests 150 random laws. These are tests, not a proof;
- plants 15 errors and says who notices them, and tests three false claims that the programs have to reject;
- proves the inequality for c ≥ 1 with the main program, and for c ≥ 0.577 with the second one;
- with `full`: proves it for c ≥ 1/20 with both programs.

If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code.

## Credit and prior work

- **The conjecture, the worst case, its value, the local maximum for c ≥ 0.924, and the step from sums of n variables to infinitely divisible laws:** P. J. Bickel and A. M. Krieger, *Extensions of Chebychev's inequality with applications*, Probab. Math. Statist. 13 (1992), 293–310, [article](https://www.math.uni.wroc.pl/~pms/files/13.2/Article/13.2.11.pdf), page 300.
- **The number 0.46576 at c = 1 for the family Z₁ − Z₂, and the question for all infinitely divisible laws:** J. Zhang, Z.-C. Hu and W. Sun, *On the measure concentration of infinitely divisible distributions*, Acta Math. Sci. 45B (2025), 473–492, [arXiv:2310.03471](https://arxiv.org/abs/2310.03471).
- **The conjecture that 0.46576 is right for all infinitely divisible laws:** P. Sun, Z.-C. Hu and W. Sun, Stat. Papers 65 (2024), 4405–4429, [doi:10.1007/s00362-024-01561-1](https://doi.org/10.1007/s00362-024-01561-1). We know it only through the next paper.
- **Its refutation with laws that are not symmetric, and the lower bound 0.3037:** S. Kang, [doi:10.5281/zenodo.25529151](https://doi.org/10.5281/zenodo.25529151).
- **Sharp inequalities of this type for other classes of laws:** R. A. Ion, C. A. J. Klaassen and E. R. van den Heuvel, [arXiv:2208.08813](https://arxiv.org/abs/2208.08813); B. Grechuk and M. Zabarankin, [arXiv:2612.03524](https://arxiv.org/abs/2612.03524).

**What the searches found.** On 24 December 2026 we searched DataCite, OpenCitations, the web, and public lists of recent proofs made with AI. We found no proof of the conjecture in these places. One title search in zbMATH answered: 22 papers since 1993 on tails, concentration and inequalities for infinitely divisible laws, by their titles none on this question. Our other queries to zbMATH, and those to Crossref, gave no answer. GitHub, Google Scholar and MathSciNet were not searched. If you know of earlier work, please open an issue.

## Status

- **The proof was found by one AI session.**
- **A second session refereed all parts by hand** on 24 December 2026: sound with fixes. It also proposed a simpler test function for c ≤ 0.577, which is used now.
- **A third session refereed the programs** on the same day: sound with fixes. It wrote the second program. It also searched for a counterexample among about 19,000 laws and found none.
- **A fourth session read the part for c ≤ 1/20** in the form with the simpler test function: sound with fixes, which are included.
- **When the paper was written,** every step was proved again. A few steps in the part for c ≤ 1/20 were simplified once more, and the programs were put into a more readable form.
- **A fifth session refereed this text** on 24 December 2026. It proved every step by hand again, computed all constants again, and read and ran both programs. It found no false statement in the proof. It asked for a few more sentences in the paper: one step in the part for c ≤ 1/20, the error of the integration rule, the rounding, and what planted errors show. They are included.
- Not in Lean. No peer review, no human expert.

## Use of AI

The proof, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Bickel and Krieger for the conjecture.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/chebyshev-infinitely-divisible).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
