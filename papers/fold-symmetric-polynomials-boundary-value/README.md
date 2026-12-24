# How far does a polynomial with rotational symmetry keep away from zero?

## In short

Take a disc made of rubber, with radius 1. A mathematical rule (an analytic function) stretches it and lays it flat again, so that no two points land on the same place. The centre stays in place, and near the centre nothing is stretched. How close to the centre can the edge come?

For all such rules the answer is classical: never closer than **1/4** (Koebe's theorem, proved by Bieberbach in 1916). If the picture has to look the same after a turn by one T-th of a full circle, the bound is larger, **4^(−1/T)**. For T = 3 this is 0.63.

What happens if the rule may only be a **polynomial with N terms**? Then the edge should stay a little farther away. In 2022 D. Dmitrishin, D. Gray, A. Stokolos and I. Tarasenko wrote down a polynomial for every T and N that they expect to come closest. They asked (Problem 1): **how large is its distance to the centre in the critical direction, and how do its coefficients behave, when N grows?**

We answer this question for all T and N.

- The distance is a **finite product of sines**, so a calculator is enough.
- It falls steadily towards 4^(−1/T) and never reaches it. We also give the size of the remaining gap, about 4^(−1/T) · π²(T+1)(T+2)/(6T·M²) with M = TN + 2.
- For the coefficients there are formulas for the beginning, the middle and the end.

**What we do not prove.** That this polynomial really comes closest, and that it never puts two points on the same place, are conjectures of the authors. They are known for some cases, for example N = 3. In general they stay open. Our result says how large the conjectured radius is, not that the conjecture is true.

![Left, a curve with three round lobes and a circle inside that it touches at three points. Right, one of these points enlarged](figure/image.svg)

The thick curve is the image of the edge for T = 3 and N = 3. The circle of radius 0.6903 touches it at three points. The dashed circle has the limit radius 0.6300. On the right the small square is enlarged.

**Status.** Draft. The proof is by hand and takes about four pages. **A second AI session has refereed it. The product, the limit and the next term are also proved in [Lean](lean/README.md). No human expert has checked it.** Details are [below](#status).

## An example with a calculator

Take T = 3 and N = 3. Then M = 3 · 3 + 2 = 11, and the polynomial is

F(z) = z + 0.40707 z⁴ + 0.09735 z⁷ (rounded).

A turn by 120 degrees does not change the picture, because the exponents 1, 4, 7 go up in steps of 3. One of the three critical points is z = −1:

F(−1) = −1 + 0.40707 − 0.09735 = −0.69028. The distance to zero is **0.69028**.

Our formula gives the same number with one sine. For odd N, multiply the numbers 4 · sin²(180° · T · l / (2M)) for l = 1, 3, 5, …, N − 2. Here only l = 1 occurs:

| Step | Value |
|---|---|
| 180° · 3 / 22 | 24.5455° |
| its sine | 0.41542 |
| squared | 0.17257 |
| times 4 | **0.69028** |

For more terms the distance falls towards 4^(−1/3) = 0.62996:

| N | 3 | 10 | 100 | 1000 |
|---|---|---|---|---|
| distance | 0.690279 | 0.636750 | 0.630036 | 0.629961 |

## The result

F(z) = z + a₂ z^(T+1) + … + a_N z^(T(N−1)+1) is the polynomial of the 2022 paper (page 14; formula (1) in our paper), and M = TN + 2.

1. **Product.** |F(e^(iπ/T))| is the product of 4 sin²(πTl/(2M)) over odd l from 1 to N − 2 if N is odd. If N is even, it is 2T/M times the product of 4 sin²(πTr/M) over r from 1 to N/2 − 1.
2. **One formula for all N.** The same number is 4^(−1/T) · sec²(π/M) · e^ε, where ε is an explicit integral. For T = 1 and T = 2 it is zero. For T ≥ 3 it is positive and close to π²(T−1)(T−2)/(6TM²), with bounds for the error.
3. **Limit.** For fixed T the number decreases strictly to 4^(−1/T). The next term is 4^(−1/T) · π²(T+1)(T+2)/(6TM²).
4. **Coefficients.** There is one uniform formula with an error bound, and from it the behaviour for a fixed index, in the middle and at the right end.

## How the proof works

1. **The coefficients are a product.** Because of TN + 2 = M, the sines in the formula can be turned around. Then the coefficients are, up to a simple factor, *q-binomial coefficients*, relatives of the numbers in Pascal's triangle. For these there is a binomial theorem, which turns the long sum into a product.
2. **The product becomes an integral.** The logarithm of a sine is a classical integral. The logarithms of all factors can be summed under the integral sign, and what remains is 4^(−1/T) · sec²(π/M) and the small correction ε.
3. **The correction is estimated** with the product formula for the hyperbolic sine.
4. **The coefficients** are compared with those of the limit function by a Taylor expansion.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 8 pages. **Start here.** Section 3 has the product, Section 4 the integral and the limit, Section 5 the coefficients, Section 6 what this says about the conjecture |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | Computes the polynomial from the formula printed in the 2022 paper and compares it with all our formulas. Each test is repeated with planted errors |
| [check/hp.py](check/hp.py) | Sine, cosine, π and integrals with 60 digits |
| [lean/](lean/README.md) | Lean 4 proof of the product, the limit and the next term for all T |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # less than a minute, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script compares the direct sum with the product (T ≤ 8, N ≤ 30) and with the integral formula, both to 40 digits. It also tests the product in exact arithmetic modulo large prime numbers (T ≤ 12, N ≤ 25). Then it tests the bounds, the expansions, the example and the table in the paper. If something is wrong, it stops with the line `CHECKS FAILED` and a non-zero exit code. **The proof does not depend on any of this.** How to check the Lean proof is described in [lean/README.md](lean/README.md).

## Credit and prior work

- **The polynomials, the question and the conjectures:** D. Dmitrishin, D. Gray, A. Stokolos, I. Tarasenko, *An extremal problem for odd univalent polynomials*, 2022, [arXiv:2208.02054](https://arxiv.org/abs/2208.02054). On page 14: "Problem 1. Determine the asymptotics of the coefficients of F⁽⁰⁾(z) and the quantity |F⁽⁰⁾(e^(iπ/T))|." For T = 2 the paper proves the value ½ sec²(π/(2N+2)) and that the polynomial is extremal and univalent.
- **T = 1:** the polynomial and the value ¼ sec²(π/(N+2)) are due to M. Brandt (1987), as cited there.
- **The product of sines in the coefficients:** the 2022 paper took it from the paper of 2021 on Suffridge polynomials named below, because it tends to the coefficients of the Koebe function. The same product is in J. Dillies, D. Dmitrishin, A. Stokolos, *On Suffridge polynomials*, 2020, [arXiv:2007.09255](https://arxiv.org/abs/2007.09255), Section 9, in a family of polynomials with a parameter μ (ours is μ = 2/T − 1). They also remark that such products are generalised binomial coefficients. Our first step makes this precise. We found there no formula for the value on the edge for this family, and nothing on symmetry for T ≥ 3.
- **N = 3, all T:** D. Dmitrishin, D. Gray, A. Stokolos, *On the Koebe quarter theorem for trinomials with fold symmetry*, 2022, [arXiv:2206.01697](https://arxiv.org/abs/2206.01697). They prove both conjectures for N = 3, with the radius 4 cos²(π(1+T)/(2+3T)). Our product gives the same number.
- **A related limit:** for related polynomials, which generalise those of T. Suffridge, two asymptotic formulas were known that together give the same limit 4^(−1/T). They are reported in D. Dmitrishin, D. Gray, A. Stokolos, [arXiv:2202.12125](https://arxiv.org/abs/2202.12125), page 16, and come from papers with A. Smorodin and M. Tohaneanu (2019, 2021). The preprint of the first one, [arXiv:1805.00554](https://arxiv.org/abs/1805.00554), already has a finite product, of squared cotangents, for the quotient of the values at two points of the edge. Our polynomials have other coefficients, and the product is another one.
- **The exact radius for T = 1:** A. Solyanik, [arXiv:2612.10241](https://arxiv.org/abs/2612.10241), and D. Gushchin, [arXiv:2612.13098](https://arxiv.org/abs/2612.13098), both December 2026. They prove Conjecture 2 for T = 1 and real coefficients, and that for N ≥ 3 the radius is smaller if complex coefficients are allowed. A. Ziegler ([doi:10.5281/zenodo.23293630](https://doi.org/10.5281/zenodo.23293630)) announced a cubic example with complex coefficients. In Section 6 we use the theorem for T = 1 to get a lower bound for the radius for all T.
- **The 2022 paper in Lean 4:** Google DeepMind, [formal-papers-2022](https://github.com/google-deepmind/formal-papers-2022), folder `arxiv/2208.02054`. According to its description, the limit of each coefficient is proved for all T and the limit of the boundary value for T = 1 and T = 2, "while general T ≥ 3 boundary-norm convergence remains open".

**What this work adds:** for T ≥ 3 the product for all N ≥ 4, the integral formula, the limit 4^(−1/T) with the next terms, and for all T the asymptotics of the coefficients with rates. We know of no earlier answer to these points.

- **Univalence for the related polynomials with N = 4:** K. Oganesyan, *Univalence of T-symmetric Suffridge type polynomials of degree 3T + 1*, [arXiv:2305.10402](https://arxiv.org/abs/2305.10402) (2023), proves a conjecture of Dmitrishin, Gray and Stokolos: these polynomials are univalent for every T. They are the generalisations of the Suffridge polynomials just mentioned, not the polynomials F of this work. For T = 3 and three terms, for example, the last coefficient is 1/7 there and 0.0973 here.

**What we have not read:** the journal version of the 2022 paper (Comput. Methods Funct. Theory, [doi:10.1007/s40315-023-00487-3](https://doi.org/10.1007/s40315-023-00487-3)), and *Symmetrization of Suffridge polynomials and approximation of T-symmetric Koebe functions* by D. Dmitrishin, A. Smorodin, A. Stokolos and M. Tohaneanu (J. Math. Anal. Appl. 503 (2021)). The second one is the source of the product in the coefficients and may contain formulas close to our first step. Of the paper of 2019 (New York J. Math. 25, 603–626) we have read the sections on these polynomials in the arXiv version. Of the work of Ziegler we have read only the abstract, and of the Lean version only the description. In the other papers we have read the introductions and the statements, but we have not checked the proofs.

**What the searches found.** On 23 December 2026 zbMATH, DataCite and the web were searched with few queries. No answer to Problem 1 for T ≥ 3 was found. We make no claim to be the first. If you know of earlier work, please open an issue.

**What stays open here:** Conjecture 1 (the polynomial is univalent and extremal) for T ≥ 3 and N ≥ 4, and Conjecture 2 (the radius is the number that we compute) for T ≥ 2 and N ≥ 4.

## Status

- **When the paper was written,** every step of the notes behind it was proved again from the beginning. No step failed.
- **Refereed by a second AI session** (also a Claude model) on 23 December 2026. It checked every step of the proofs by hand, compared the formula and the question with the pages of the 2022 paper, tested the theorems with its own programs, and planted errors in ours. It found no gap in the proofs. It asked for corrections in the text, above all on earlier work.
- **Partly in Lean 4** ([lean/](lean/README.md)), without `sorry`: the product for all T and N, the limit 4^(−1/T) for every T, that the number always lies above the limit, the exact value for T = 1 and T = 2, upper and lower bounds, and the next term. The Lean proof of the limit is another one than in the paper: it needs no integral. Not in Lean: the integral formula, that the number decreases strictly, the asymptotics of the coefficients, and Section 6. The Lean part was made after the referee's report. We have not compared our Lean statement with the one of Google DeepMind.
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Dmitrishin, Gray, Stokolos and Tarasenko for the polynomials and the question.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
