# Do Lagrange interpolants have their zeros where the Taylor sections have them?

**In short.** Take a function f that is the sum of a power series a_0 + a_1 z + a_2 z² + … in a disc (an *analytic* function; the series is its *Taylor series*). Cut off the series after the power n. Or take the polynomial of degree n that agrees with f at n + 1 equally spaced points of a smaller circle. M. A. Bokhari and M. Iqbal (1995) conjectured that the two polynomials are always very close to each other near the zeros of the first one, so that the zeros go together one by one. **This is false.** But the statement about the zeros that they wanted to derive from it **is true**, and it follows from theorems that were known before. The theorem that they prove in the paper, for the functions zᵐ/(ρ − z), is not touched by this.

- **The conjecture fails for every pair of radii.** For each choice of the two radii there is a function without zeros for which the conjectured inequality fails for infinitely many n, on whole circles and by any factor.
- **The reason is simple.** The Taylor section can have two zeros that are extremely close to each other. A tiny change then moves both of them far away, compared with their distance.
- **The large picture stays the same.** For suitable n the zeros of the interpolants spread evenly over the circle of convergence, just as for the Taylor sections. No conjecture is needed for this.

![Left: twelve zeros of the Taylor section and of the interpolant in the disc of radius 2. They seem to agree. Right: enlarged 400 times near 1.7. The section has the zeros 1.700 and 1.701, the interpolant has the zeros 1.7006 plus and minus 0.0047 i, outside the small circles.](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is false. Proved by hand ([PROOF.md](PROOF.md)). The construction was found by one AI session. A second AI session checked it, closed a gap (the function might have had a zero on the boundary circle), made it simpler and wrote this page. A third AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step again, found no error in the proofs, and confirmed the formulas with its own program and other numbers. It corrected one rounded number in the example and added the remark on the last sentence of the conjecture, which no other session has checked. There is no proof in Lean, and no human expert has checked the page. We found no earlier answer to the conjecture in the places searched, see [prior work](#prior-work). For the second statement, the true one, we claim nothing: see [what is known](#what-is-known-and-what-is-added).

## An example with numbers

Let x = z/1.7 and S(z) = 1 − 12x¹¹ + 11x¹². This polynomial has a double zero at z = 1.7. It is the Taylor section of degree 12 of the function f(z) = exp(−12x¹¹ + 11x¹²).

Now take the 13 points with z¹³ = 1 on the circle |z| = 1, and let L be the polynomial of degree 12 that agrees with f at these points. Its difference to S is very small. At z = 1.7 it is

L(1.7) − S(1.7) = 0.000505, about ½ · (1/1.7)¹³.

But S(1.7) = 0. So near 1.7 the small difference is larger than S itself.

Finally, move the coefficients a little, so that S has the two zeros 1.700 and 1.701 instead of the double zero. The conjecture speaks of the circles round these two zeros with half their distance as radius, here 0.0005. On these circles the difference |L − S| should be smaller than |S|. In fact it is more than 28 times as large. The zeros of L nearby are 1.7006 ± 0.0047 i. They are far outside the circles.

This is one value of n, and this f is analytic in the whole plane. So it does not contradict the conjecture yet. For that we need one function that is analytic exactly in a disc, with infinitely many bad n. It is f = exp(g_1 + g_2 + …), where each g_i consists of two powers of z, with much higher exponents than those before.

## What was asked

**M. A. Bokhari and M. Iqbal**, *Asymptotic distribution of the zeros of certain Lagrange interpolants*, Proceedings of the Edinburgh Mathematical Society 38 (1995), 99–106, [doi:10.1017/S0013091500006222](https://doi.org/10.1017/S0013091500006222), free to read.

A_ρ is the class of functions that are "analytic in the open disk |z| < ρ but non-analytic on |z| = ρ" (p. 99). S_n(z, f) is the Taylor section. L_n(z, f) is the polynomial of degree n that interpolates f in the n + 1 roots of zⁿ⁺¹ − σⁿ⁺¹ = 0, with 0 < σ < ρ. P_n is L_n − S_n. (The paper writes L_n with a superscript σ. We leave it out, also in the quotations.) The authors consider the distinct zeros z_{1,n}, …, z_{l,n} of S_n in |z| < ρ, without those that belong to the zeros of f. They put (p. 105)

ε_{k,n} = ½ min { min_{j≠k} |z_{j,n} − z_{k,n}|, ρ − 1, ρ²/σ − ρ }.

Then they write (p. 105):

> "**Conjecture.** *Let f ∈ A_ρ, σ > 0 and ρ > max{1, σ}. If C_{k,n} denotes the boundary of the disk |z − z_{k,n}| < ε_{k,n}, k = 1, 2, …, l, then for all sufficiently large values of n* |P_n(z, f)/S_n(z, f)| < 1, ∀z ∈ C_{k,n}, *k = 1, 2, …, l. Moreover, ε_{k,n} → 0 as n → ∞.*"

*How we read it.* If the disc contains only one of these zeros, the minimum over j ≠ k is left out. One can also count the zeros on the circle |z| = ρ, or in the whole plane. Our example works then too, because more zeros can only make the numbers ε_{k,n} smaller. "For all sufficiently large n" is essential: we show that the inequality fails for infinitely many n, not for all large n.

The theorem of Rouché says: if one adds to a polynomial something that is smaller than the polynomial everywhere on a circle, then the number of zeros inside the circle stays the same. So if the conjecture were true, each circle would contain one zero of L_n. On p. 106 the authors recall two classical theorems about S_n. By Jentzsch, every point of the circle |z| = ρ is a limit of zeros. By Szegő, for a suitable sequence of n, the arguments of the zeros are evenly distributed. They conclude: "We stress that the results of Jentzch and Szegö are valid for L_n(z, f), σ < ρ, in place of S_n(z, f) provided that our conjecture is true."

**What the paper proves.** For the functions zᵐ/(ρ − z) the inequality is a theorem (Lemma 2.1). There is no contradiction to our example. The zeros of these sections, apart from 0, are equally spaced on a circle, so no two of them are very close.

## The answers

**Theorem 1.** Let 0 < σ < ρ. There is a function f in A_ρ, with real Taylor coefficients and without zeros in |z| < ρ, and there are infinitely many n, say n_1 < n_2 < …, for which S_n has two different zeros w and w′ in |z| < ρ, with |P_n/S_n| > i for n = n_i everywhere on the discs round w and w′ with radius ½|w − w′|.

For ρ > 1 the circles of the conjecture lie in these discs. So the inequality fails on two whole circles, and L_n has no zero inside of them.

**The last sentence of the conjecture,** ε_{k,n} → 0, is a separate statement. It is not true for all functions either, for a simpler reason: a Taylor section can have just two zeros in the disc |z| < ρ, far away from each other. [PROOF.md](PROOF.md), Section 5, has a function in A_ρ for which this happens for every n ≥ 4.

**Theorem 2.** Let 0 < σ < ρ and f ∈ A_ρ, and let a_n be the Taylor coefficients of f. For every sequence of n with |a_n|^{1/n} → 1/ρ, the zeros of L_n are uniformly distributed on the circle |z| = ρ in the limit. In words: for large n nearly all zeros lie close to this circle, and they are spread evenly along it. In particular the theorems of Jentzsch and Szegő hold for L_n in place of S_n.

**The idea of the proof of Theorem 1.** Suppose that S_n has a double zero at w. We compute L_n(w) for a function exp(G + pzⁿ⁻¹ + qzⁿ) with a fixed polynomial G. For large n it is close to (σ/w)ⁿ⁺¹ · E(2 − E)/2, where E = exp(G(w)). This is not 0 if E ≠ 2. Then the double zero is split into two zeros so close to each other that S_n is much smaller than this number on the discs. Later blocks do not change S_n at all, and they change L_n as little as we like.

**The idea of the proof of Theorem 2.** The highest coefficient of L_n is almost the same as the one of S_n, because σ < ρ. Three simple estimates for L_n are then enough for the classical argument.

## What is known and what is added

- **From the paper:** the conjecture, the case of the functions zᵐ/(ρ − z), and the question about the theorems of Jentzsch and Szegő for L_n.
- **Theorem 2 is a use of known tools, and we do not claim it.**
  - J. L. Walsh, *The analogue for maximally convergent polynomials of Jentzsch's theorem*, Duke Math. J. 26 (1959), 605–616, [doi:10.1215/S0012-7094-59-02658-4](https://doi.org/10.1215/S0012-7094-59-02658-4). By its title it is about polynomials that converge as fast as possible, and the interpolants L_n are of this kind. We have not read it.
  - M. Simkani, *Accumulation of zeros of approximating and interpolating polynomials*, Approximation Theory V (1986), 555–558. The review says that Lagrange interpolants in the roots of unity are considered. We have not read it.
  - H.-P. Blatt, E. B. Saff and M. Simkani, *Jentzsch–Szegő type theorems for the zeros of best approximants*, J. London Math. Soc. (2) 38 (1988), 307–316, [doi:10.1112/jlms/s2-38.2.307](https://doi.org/10.1112/jlms/s2-38.2.307).
  - K. G. Ivanov and E. B. Saff, *Behavior of the Lagrange interpolants in the roots of unity*, Lecture Notes in Mathematics 1435 (1990), 81–87, [free PDF](http://www.math.vanderbilt.edu/saffeb/texts/112.pdf). The authors treat the harder case in which the nodes lie on the circle of convergence itself (σ = ρ). They quote a theorem of R. Grothmann (*On the zeros of sequences of polynomials*, J. Approx. Theory 61 (1990), 351–359, [doi:10.1016/0021-9045(90)90012-F](https://doi.org/10.1016/0021-9045(90)90012-F); we know it only from this quotation and from its review), and for σ < ρ its conditions are easy to check. So Theorem 2 follows from it in a few lines.
- **Not found elsewhere:** the answer to the conjecture (Theorem 1 and the remark on its last sentence).
- **Not answered:** whether a rational function can violate the inequality, whether the inequality is true if the zeros of S_n are not extremely close to each other, and whether for every f it is true at least for infinitely many n.

This is a small answer to a side question. The main theorem of the paper stands, and so does the statement on the zeros that the authors had in view. The function in Theorem 1 is made for the purpose. For functions that one meets in practice the zeros may well go together as the authors expected.

## Prior work

**The search (24 December 2026).** We found no earlier answer to the conjecture in these places:

- zbMATH: papers with this one in their reference list (none listed), and title searches on zeros of interpolating polynomials, Jentzsch and Walsh equiconvergence, judged by titles and some reviews;
- OpenCitations: no citing paper listed;
- DataCite: records of M. A. Bokhari, and records on zeros of interpolants, Taylor sections and overconvergence;
- the paper of Ivanov and Saff, read in full. It has a conjecture of its own, about the size of coefficients in the case σ = ρ. We say nothing about that one;
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub, arXiv and Crossref. One title search in zbMATH, for zeros together with Lagrange interpolation, got no answer. The others were answered, some of them only when they were repeated. The older papers in the list above were not read, except the one of Ivanov and Saff. We have also not read the book of A. Jakimovski, A. Sharma and J. Szabados, *Walsh Equiconvergence of Complex Interpolating Polynomials* (Springer, 2006), which is about the same interpolants. Its review in zbMATH goes through the chapters and does not mention the zeros of the interpolants. A recent record of A. Henriksson on zeros of Taylor sections of entire functions without zeros ([doi:10.5281/zenodo.24876693](https://doi.org/10.5281/zenodo.24876693), 5 December 2026) answers another question, judged by its title.

## Checking

```sh
sh check.sh             # about one second, needs Python 3.9
```

[check.py](check.py) proves the numbers of the example, and three more examples with n up to 40, with exact fractions and a bound for the terms left out. Then it tests a function with two blocks (n = 5 and n = 250) with 170 digits: at the second block L_n(w), scaled, is 0.31077059, and the formula predicts the same digits. It also computes the zeros of L_n for a sample function with n = 20, 40, 80 and compares them with the even distribution. A short exact test belongs to the remark on the last sentence of the conjecture. At the end, three false statements must be recognised as false ("planted errors" in the output, [check.out](check.out)). [picture.py](picture.py) draws the picture.

## Use of AI

The example, the proofs, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Bokhari and Iqbal for the conjecture.
