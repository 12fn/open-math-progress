# The partition function of the two-species open exclusion process at roots of unity

## In short

Take a row of places. Each place is empty (white), or holds a light (grey) or a heavy (black) particle. Neighbours change places at random. A step of a heavier particle to the right has rate 1, a step to the left has rate q. Black particles also enter and leave at the two ends of the row, with rates α, β, γ, δ. After a long time each pattern of colours has a fixed share of the time:

**share of a pattern = weight of the pattern ÷ sum of all weights.**

The weights are polynomials in α, β, γ, δ and q with nonnegative coefficients.

**A small example.** Two places, one of them grey, and the rates α = 2, β = 3, γ = 1, δ = 6:

| Pattern | Weight | at q = −1 |
|---|---|---:|
| black, grey | 6 + 14q + 6q² | −2 |
| grey, black | 14 + 12q | 2 |
| grey, white | 6 + 6q + q² | 1 |
| white, grey | 6 + 7q | −1 |
| **sum** | 32 + 39q + 7q² = (1 + q)(32 + 7q) | **0** |

At q = −1 **the sum is zero, although no single weight is.** The sum is zero at q = −1 for all rates with αβ = γδ. For special rates of this kind the single weights are zero too, for example if all four rates are 1.

A rate cannot be negative, so q = −1 describes no particles. *We treat the weights as formal polynomials.* If all rates are positive and q ≥ 0, no sum of weights is ever zero. But one can ask: put q equal to a *root of unity* of order L, that is, a complex number whose L-th power is 1 and no earlier power. **For which row lengths is the sum of all weights zero, whatever the other rates are?** The paper answers this exactly, for four equal rates and for natural families of four different rates.

- **In one kind of family the sum vanishes either together with all single weights or exactly L row lengths earlier.**
- **There is a simple reason for the first early zero.** At certain lengths the sum is one weight times a product and a *q-binomial coefficient*. In the example this coefficient is 1 + q. At a root of unity it can be zero.
- **That the sum vanishes in the stated cases can be read off a known formula.** The work is the exact rule, the proof that it does not vanish otherwise, and the comparison with the single weights.
- **When all single weights vanish** is a short consequence of published formulas. It contains a conjecture of Patxi Laborde-Zubieta from 2017 for q = −1.
- **Status:** hand proofs with exact programs. Two AI referees checked the work with separate programs, the first the notes behind the paper, the second the paper itself. Neither found an error in the theorems. Their corrections are made, and **the corrected text has not been refereed again.** The second referee did not have the thesis. Another AI session compared the quotations from it a second time. Nothing is checked in Lean, nothing is peer reviewed, and no human expert has reviewed it.

## What is proved

A word has r grey letters and n black or white ones. Let q have order L ≥ 2, and let R be the remainder of r modulo L. "Vanishes" always means: for all rates in the family.

**Theorem 1 (equal rates).** Let α = β = γ = δ.

- *L even, R ≤ L/2:* the sum of all weights vanishes exactly for n ≥ L + 1 − 2R, and so do all single weights.
- *L even, R > L/2:* the sum vanishes exactly for n ≥ 2L + 1 − 2R, all single weights only for n ≥ 3L + 1 − 2R.
- *L odd:* the single weights never all vanish. The sum vanishes exactly if R ≥ 1 and

```math
(1-R)\bmod L\ \le\ (n+r)\bmod L\ \le\ R-1 .
```

For example, for r = 1 and odd L the sum vanishes exactly if L divides n + 1. For r = 0 the vanishing for n ≥ L + 1 was known (Corteel, Stanley, Stanton and Williams, Remark 4.12).

**Theorem 2 (four rates).** Write the rates with parameters a, b, c, d:

```math
\alpha=\frac{1-q}{(1+a)(1+c)},\quad \beta=\frac{1-q}{(1+b)(1+d)},\quad \gamma=-ac\,\alpha,\quad \delta=-bd\,\beta .
```

1. On the family $`ab=q^{-i}`$, $`cd=q^{-j}`$ let p and p′ be the remainders of i − r and j − r modulo L. All single weights vanish exactly for n ≥ p + p′ + 1. The sum vanishes from the same n on if p + p′ + R ≤ 2L − 2, and **exactly L steps earlier** if p + p′ + R ≥ 2L − 1.
2. On $`\alpha\beta=q^e\gamma\delta`$ the single weights never all vanish. The sum vanishes exactly if R ≥ 1 and

```math
(1+e-R)\bmod L\ \le\ (n+r)\bmod L\ \le\ R-1 .
```

The paper also treats the other families of this type and the version with a fugacity. The numbers are complex. In characteristic 3, for example, the "only if" part is false.

**The single weights.** For nonzero rates and q not 0 or 1, all weights vanish exactly if there are integers i, j ≥ r with i + j ≤ 2r + n − 1 and

```math
q^i ab=q^j cd=1\qquad\text{or}\qquad q^i ad=q^j bc=1 .
```

For α = β and γ = δ the greatest common divisor of all weights is the product of $`\alpha+q^k\gamma`$ for k from r to r + ⌈n/2⌉ − 1.

**The conjecture for q = −1.** For equal rates and an even number r of grey letters, all weights vanish as soon as there are three black or white letters. This is Conjecture 3.2.6 (p. 109) of Laborde-Zubieta's thesis. The thesis already has the case r = 0, the case of odd r, the reduction to n = 3 and an experimental check up to r = 6. The remaining case is even r ≥ 2. The bound three is best possible.

**An example with the shift by L = 2.** Take q = −1, one grey letter, γ = −β, δ = −α. The sum vanishes for every n ≥ 1, all single weights only for n ≥ 3. For α = 1, β = 2 and n = 1 the weights are 1, −1, 2, −2.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 10 pages. **Start here.** Section 3 begins with the simple reason, Section 6 has the example |
| [check/tableaux.py](check/tableaux.py) | The weights from their definition, by listing all tableaux |
| [check/example.py](check/example.py) | The examples, the conjecture for small sizes, and the example in characteristic 3 |
| [check/formula.py](check/formula.py) | The closed formulas against the tableaux, also with a fugacity other than 1, and the comparison with the printed form in arXiv:1505.00843v3 |
| [check/singular.py](check/singular.py) | The product formulas at the special lengths |
| [check/criterion.cpp](check/criterion.cpp) | The criterion for the single weights, for all parameters in three small finite fields |
| [check/totals.cpp](check/totals.cpp) | The statements on the sum in Theorems 1 and 2 |
| [check/lemma.py](check/lemma.py) | Lemma 6, by counting remainders |
| [check/gcd.py](check/gcd.py) | The greatest common divisor |
| [check/tab.h](check/tab.h) | A faster way to the weights, used by the two C++ programs |
| [check/realzeros.py](check/realzeros.py) | A floating-point search for an open question. It proves nothing |
| [check/referee/](check/referee/) | Programs of the first AI referee. Labels and comments were adapted. A further program, mainly on zero rates and on q = 0 and 1, which the paper does not treat, was left out |
| [check/run.sh](check/run.sh) | Runs the programs and compares the output with the `.log` files |

## Check it yourself

```sh
sh check/run.sh         # a few seconds on one core, should end with ALL CHECKS PASS
sh check/run.sh long    # larger ranges and the referee's programs, about half a minute
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and g++ with C++17. Only the long version needs the packages sympy and numpy.

**What the programs do not show.** They test finitely many cases. The single weights are tested for short rows only (at most 7 places). The test of the sums in Theorems 1 and 2 works modulo large primes at random rates. A value that is not zero proves that the sum is not identically zero. A value zero is only strong evidence. The theorems rest on the proofs, and the proofs rest on quoted results, above all the relations between the weights and the closed formula for the sum.

## Credit and prior work

- **The weights as polynomials, and their relations:** S. Corteel, O. Mandelshtam and L. Williams, "Combinatorics of the two-species ASEP and Koornwinder moments", Advances in Mathematics 321 (2017), 160–204, [doi:10.1016/j.aim.2017.09.034](https://doi.org/10.1016/j.aim.2017.09.034), [arXiv:1510.05023](https://arxiv.org/abs/1510.05023).
- **The closed formula for the sum:** for r = 0, S. Corteel, R. Stanley, D. Stanton and L. Williams, "Formulae for Askey–Wilson moments and enumeration of staircase tableaux", Transactions of the AMS 364 (2012), 6009–6037, [arXiv:1007.5174](https://arxiv.org/abs/1007.5174). For all r, D. Stanton in S. Corteel and L. Williams, "Macdonald–Koornwinder moments and the two-species exclusion process", Selecta Mathematica 24 (2018), 2275–2317, [arXiv:1505.00843](https://arxiv.org/abs/1505.00843), and Y. Cho, D. Kim, J. S. Kim, H. Lee, J. Liu and M. Song, [arXiv:2606.14241](https://arxiv.org/abs/2606.14241), Theorem 4.15. A footnote in the paper says which form of the second source we use. Integral formulas for the partition function of the two-species process were given before by M. Uchiyama, Chaos, Solitons & Fractals 35 (2008), 398–407, [arXiv:cond-mat/0703660](https://arxiv.org/abs/cond-mat/0703660).
- **The single weights:** K. Mallick and S. Sandow, "Finite-dimensional representations of the quadratic algebra: applications to the exclusion process", Journal of Physics A 30 (1997), 4513–4526, [arXiv:cond-mat/9705152](https://arxiv.org/abs/cond-mat/9705152), have the main ideas for r = 0 and positive rates. The product form at the special lengths goes back to C. Enaud and B. Derrida (2004).
- **The conjecture for q = −1, the known cases and the recurrence:** P. Laborde-Zubieta, [doctoral thesis](https://theses.hal.science/tel-01679732), Université de Bordeaux, 2017.

The paper has the complete list.

**What the searches found.** Two audits by separate AI sessions searched for earlier work on 22 December 2026. The same day GitHub was searched, in files, for the thesis and the topic, with no hit. We found no earlier statement of Theorems 1 and 2, and we did not find the criterion for the single weights or the greatest common divisor stated. Work that is not indexed, or a remark inside a paper, can be missed. If you know of earlier work, please open an issue.

## What is still open

- A bijective explanation of the zeros, above all of those that come L steps early.
- Single real values of the common rate: for q a root of unity other than 1, does the sum vanish for a real nonzero rate only if it vanishes for all rates?
- The complete set of zeros for four rates.
- A Lean formalisation.

## Use of AI

The proofs, the programs, the refereeing, the prior-work audits and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Corteel, Mandelshtam and Williams for the weights and their relations, and Corteel and Williams (with Stanton) and Cho and coauthors for the formula of the sum.

## Licence

Code and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
