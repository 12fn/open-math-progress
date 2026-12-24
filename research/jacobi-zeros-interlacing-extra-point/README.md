# Zeros of Jacobi polynomials: the extra point can be in the wrong gap

**In short.** Jacobi polynomials are a classical family of functions. They are used, for example, for computing areas numerically. Each one is given by its degree and by two numbers α and β, both larger than −1, and it has as many zeros between −1 and 1 as its degree. Take one of degree n + 1 and mark its zeros on a line. Then there are n gaps between neighbouring zeros. Take a second one of degree n − 1, with α changed to α + t. In many cases its n − 1 zeros lie in n − 1 different gaps, so exactly one gap stays empty. One more point in this gap makes the pattern perfect: the two sets of points then alternate.

In 2011 K. Driver, A. Jooste and K. Jordaan proved such results for t = 0, 1, 2, 3, 4, each time with a formula for a point in the empty gap. They conjectured that the formula for t = 0, 1, 2 also works for all t between 0 and 2.

- **The conjecture is false.** We are not the first to say so. Jingzhi Chen announced a disproof in a preprint registered on 21 December 2026 ([doi 10.5281/zenodo.25468826](https://doi.org/10.5281/zenodo.25468826)). We found our example without knowing of it. For n = 2, α = 0, β = 3/2, t = 1/2 the point of the formula falls into a gap that is already occupied, and the empty gap stays empty. This can be checked by hand.
- **But the picture behind it is right in most cases.** The n − 1 zeros do lie in different gaps for all t with 0 < t ≤ 4, not only up to 2, whenever α ≥ −t/2. For instance for every α ≥ 0. (The only exception: one of them can be a zero of the first polynomial too.) We prove this with a classical method of Sturm. Only the formula for the point in the empty gap fails.

> **Checking status (23 December 2026):** short hand proofs, with exact computer tests. The notes behind this page were refereed once, by a separate AI session with its own programs. That referee found the counterexample sound, and added the simpler example shown here and the theorem. For this page the theorem was proved again from the start, partly in a different way, and tested with a new program. The text of this page, with all proofs, was then refereed once, by another AI session, against page images of the source and with its own programs. It found no error in the proofs. Its corrections, all small, are included. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (24 December 2026):** Jingzhi Chen's preprint *Separation and vacant gaps of Laguerre zeros with an application to Jacobi polynomials* ([doi 10.5281/zenodo.25468826](https://doi.org/10.5281/zenodo.25468826), registered on 21 December 2026) came before this page. Its abstract says that it disproves this conjecture, and that it "classifies the universally valid shifts in three gap formulas". So the disproof is Chen's result first. We have read only the abstract. We do not know whether the paper has our example or our theorem. We found no earlier proof of the theorem, but our search was limited. See [Not checked](#not-checked) and [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

K. Driver, A. Jooste, K. Jordaan, *Stieltjes interlacing of zeros of Jacobi polynomials from different sequences*, Electronic Transactions on Numerical Analysis 38 (2011), 317–326, [PDF](https://etna.ricam.oeaw.ac.at/vol.38.2011/pp317-326.dir/pp317-326.pdf). On page 319:

> Numerical experiments suggest that results analogous to those proved in Theorem 2.1 and its Corollary also hold as t varies continuously between 0 and 4.
>
> CONJECTURE 2.5. For t ∈ (0, 2), if $`P_{n-1}^{\alpha+t,\beta}`$ and $`P_{n+1}^{\alpha,\beta}`$ are co-prime, the zeros of $`P_{n-1}^{\alpha+t,\beta}`$ and $`\frac{\beta^2-\alpha^2+t(\beta-\alpha+2n(n+\beta+1))}{(2n+\alpha+\beta+t)(2n+\alpha+\beta+2)}`$ interlace with the zeros of $`P_{n+1}^{\alpha,\beta}`$.

*Co-prime* means: no common zero. *Interlace* means that the two sets of points alternate on the line. Page 318 says that α, β > −1. We call the fraction the **extra point**.

## The example, by hand

Take n = 2, α = 0, β = 3/2, t = 1/2.

**The polynomial of degree 3.** It is $`P_3^{0,3/2}(x)=\frac1{128}\,c(x)`$ with

```math
c(x)=715x^3-429x^2-231x+73 .
```

**The polynomial of degree 1.** $`P_1^{a,b}`$ has the zero (b − a)/(a + b + 2). Here a = 1/2 and b = 3/2, so the zero is **1/4**.

**The extra point.** The numerator is 9/4 + ½(3/2 + 4 · 9/2) = 12, the denominator is 6 · 15/2 = 45. So the extra point is **4/15**.

**Where are the zeros of c?**

| x | −1 | 0 | 1/4 | 4/15 | 1 |
|---|---:|---:|---:|---:|---:|
| c(x) | −840 | 73 | −25/64 | −749/135 | 128 |

The sign changes three times, so the three zeros lie in (−1, 0), in (0, 1/4) and in (4/15, 1). Both 1/4 and 4/15 lie between the second and the third zero. The gap between the first and the second zero is empty. The polynomials have no common zero, since c(1/4) ≠ 0. So the conjecture is false. ∎

All signs are strict. So the example stays valid if α, β and t are changed a little.

## What is proved

**Theorem.** Let n ≥ 2, 0 < t ≤ 4, β > −1 and α > −1, and let **α ≥ −t/2**. Let $`y_1<\dots<y_{n-1}`$ be the zeros of $`P_{n-1}^{\alpha+t,\beta}`$. Then $`P_{n+1}^{\alpha,\beta}`$ has a zero in each of the n open intervals

```math
(-1,y_1),\ (y_1,y_2),\ \dots,\ (y_{n-2},y_{n-1}),\ (y_{n-1},1).
```

**What this means.**

- All $`y_i`$ lie strictly between the smallest and the largest zero of $`P_{n+1}^{\alpha,\beta}`$.
- If there is no common zero, the $`y_i`$ lie in n − 1 different gaps, and exactly one gap is empty. A further point completes the interlacing **if and only if** it lies in this empty gap.
- There is at most one common zero. If there is one, the $`y_i`$ interlace with the other n zeros of $`P_{n+1}^{\alpha,\beta}`$.

By the reflection x → −x the same holds if t is added to β instead of α, under the condition β ≥ −t/2.

The proof is in [PROOF.md](PROOF.md).

**How the proof works.** After multiplication with a simple positive factor each of the two polynomials solves an equation u″ + Qu = 0. The larger Q is, the faster a solution must return to zero. This is Sturm's comparison theorem (1836). For α ≥ −t/2 the function Q of the polynomial of degree n + 1 is larger everywhere. So this polynomial has a zero between any two zeros of the other one. The behaviour at −1 and 1 gives the two outer intervals.

## What was known, and by whom

- **Driver, Jooste and Jordaan (2011)**, Theorem 2.1: for t = 0, 1, 2 the extra point is right, for all α, β > −1 (their remark says that t = 0 is due to J. Segura). For t = 3 and t = 4 they give other formulas. They also treat common zeros. These theorems are not affected by our example, and they are not limited to α ≥ −t/2. So for t = 1, 2, 3, 4 our theorem says nothing new. For the values of t in between, the authors report numerical experiments that suggest similar results (page 319, quoted above).
- The equation u″ + Qu = 0 for Jacobi polynomials is in G. Szegő's book *Orthogonal Polynomials*, Section 4.24. The comparison method is classical.

## What is not proved

- **The range −1 < α < −t/2**, for t between 0 and 2 (and t ≠ 1). Here the comparison fails near x = 1. We do not know whether the zeros always lie in different gaps. In 250 random cases of our program from this range, with n ≤ 6, they do. The referee of the notes tested 20,000 random cases from the whole range α > −1, with 0 < t < 4 and n ≤ 8, in floating point numbers, and also saw no failure. The referee of this page tested 25,502 cases from the open range with n ≤ 8, with 30 digits, and saw none either. This is not a proof.
- **A correct formula** for a point in the empty gap for t which is not a whole number. We have none.
- **How often the extra point fails.** In a table of 1152 parameter sets (n = 2, 3, 4) it fails in 19. This only shows that the example is not isolated.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) works with fractions only. It checks the example, makes the table with 1152 parameter sets, tests the equation and the comparison at 300 random points, and tests the theorem for 250 random parameter sets ([check.out](check.out)).

## Not checked

- **Not read: the preprint of Jingzhi Chen** ([doi 10.5281/zenodo.25468826](https://doi.org/10.5281/zenodo.25468826)), except for its abstract. It may contain our theorem, or answer one of the open points above.
- We have no list of the papers that cite the source. Some queries to zbMATH on the authors failed, and Crossref could not be used.
- **Not read:** K. Driver, K. Jordaan, N. Mbuyi, *Interlacing of the zeros of Jacobi polynomials with different parameters*, Numer. Algorithms 49 (2008), 143–152. By the description in the source it treats degrees that are equal or differ by one.
- **Not read:** D. K. Dimitrov, M. E. H. Ismail, F. R. Rafaeli, *Interlacing of zeros of orthogonal polynomials under modification of the measure*, J. Approx. Theory 175 (2013), 64–76, [doi 10.1016/j.jat.2013.07.007](https://doi.org/10.1016/j.jat.2013.07.007). As far as we know, it treats equal and consecutive degrees. Here the degrees n + 1 and n − 1 differ by two.
- K. Jordaan and V. Kumar, *Separating zeros of polynomials using an added interlacing point*, [arXiv 2604.03680](https://arxiv.org/abs/2604.03680) (2026), was read. It has a general method for such extra points. In its own theorems the degrees are equal or differ by one, the parameters of the Jacobi polynomials change by one, and Conjecture 2.5 is not mentioned. So it does not contain our example or our theorem. In a table it quotes a theorem for polynomials of degrees n + 1 and n − 1 that satisfy a suitable recurrence relation, from K. Driver and K. Jordaan, *Bounds for extreme zeros of some classical orthogonal polynomials*, J. Approx. Theory 164 (2012), 1200–1204. We have not read that paper.
- Three later papers were searched only for words, not read in full. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Driver, Jooste and Jordaan for the question.
