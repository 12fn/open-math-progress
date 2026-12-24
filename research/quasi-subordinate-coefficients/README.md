# Coefficients of quasi-subordinate functions: a conjecture from 1991

**In short.** Take a power series f with coefficients of size at most 1. Replace z by an analytic function w(z) with w(0) = 0 and |w| ≤ 1, and multiply the result by an analytic function φ with |φ| ≤ 1. How large can the coefficient of zⁿ become? F. Ren, S. Owa and S. Fukui (1991) found the best bound for n = 1 and n = 2. They conjectured a formula for all n. Its values are always below 3. **The formula is false for every n ≥ 3.** The best bound does not stay below any fixed number: it grows like √n.

- **The case n = 3 can be checked by hand.** With φ = (2 − 3z + 4z²)/(4 − 3z + 2z²), w(z) = z and f = 1 + z − z² + z³, the coefficient of z³ is 241/128 = 1.8828. The conjecture allows at most 1.8546.
- **All n ≥ 3.** The same φ works for n = 3 to 18. For n ≥ 19 a polynomial with 20 coefficients ±1/√40 is enough.
- **The true size.** The best bound U_n lies between √(n+1)/2 and √(n+1), and U_n/√(n+1) tends to 1. The exact value of U_n for n ≥ 3 stays open.

![Top: the sizes 1/2, 3/8, 15/32, 69/128 of four coefficients add up to 1.8828, more than the conjectured limit 1.8546. Bottom: for n up to 40 the conjectured constants stay below 3, the examples lie above them from n = 3 on, and the upper bound is the square root of n + 1.](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is false. Proved by hand ([PROOF.md](PROOF.md)). The failure for every n ≥ 3 and the bounds √(n+1)/2 and √(n+1) are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of this part. The limit of U_n/√(n+1) is not in Lean. One AI session found counterexamples for all n ≥ 3. A second one checked them, found the simpler example for large n, wrote the proofs, the Lean file and this page. A third AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step again, also the limit, confirmed the numbers with its own programs, and found no error in the proofs. It corrected two numbers in the column "computed, not proved" of the table below. No human expert has checked the page. We found no earlier answer in the places searched, but the papers closest to the question could not be read, see [prior work](#prior-work).

## The question

Let f and g be analytic in the unit disc |z| < 1. The function g is *quasi-subordinate* to f if

g(z) = φ(z) f(w(z)),

where φ and w are analytic in the disc, |φ| ≤ 1, |w| ≤ 1 and w(0) = 0. M. S. Robertson introduced this notion in 1970. With φ = 1 it is the usual subordination. With w(z) = z it says that |g| ≤ |f| at every point.

Write f = a₀ + a₁z + a₂z² + … and g = b₀ + b₁z + b₂z² + …. Let U_n be the smallest number with

|b_n| ≤ U_n · max(|a₀|, |a₁|, …, |a_n|)

for all such pairs. **Fuyao Ren, Shigeyoshi Owa and Seiichi Fukui**, *Some inequalities on quasi-subordinate functions*, Bulletin of the Australian Mathematical Society 43 (1991), 317–324, [doi:10.1017/S0004972700029117](https://doi.org/10.1017/S0004972700029117), proved U₀ = 1, U₁ = 5/4 and U₂ = 7(1 + 2√7)/27 = 1.6311. They note that Robertson already had the bounds 1 and 5/4 in the companion problem, where f and g have no constant term. These two bounds, and that they cannot be improved, are also Theorem 3 of a paper by Suk-Young Lee (1975), see [below](#what-is-known-and-what-is-added). That paper has no such bound for the later coefficients. On page 323 they write:

> "CONJECTURE: If g(z) = Σ b_n zⁿ is quasi-subordinate to f(z) = Σ a_n zⁿ, then |b_n| ≤ U_n max(|a₀|, |a₁|, …, |a_n|), where |U_n| = max U_n(t) = max_{0≤t<1} (1 + 2t − tⁿ − tⁿ⁻¹). […] We know that it is true for n = 1, 2, but, for n ≥ 3, it is also an open problem."

**A misprint.** The last exponent is printed as n − 1. It must be n + 1. With n − 1 the formula gives 1 for n = 1 and 5/4 for n = 2, which contradicts the proved values. With n + 1 it gives 5/4 and 1.6311, and it fits the functions that the authors name as the extremal ones. So we use

c_n = max over 0 ≤ t ≤ 1 of 1 + 2t − tⁿ − tⁿ⁺¹.

The printed formula gives a smaller number, namely c_(n−1). So the examples refute both readings.

In the companion problem without constant terms, the numbers c_(n−1) are the best constants for n = 1, 2, 3, by the paper itself. We do not think that the formula was meant for that problem, because the authors call the case n = 3 open. But read in this way it is false, too, namely for every n ≥ 4 ([PROOF.md](PROOF.md), Section 7).

**Where the formula comes from.** Take w(z) = z and φ(z) = (z + t)/(1 + tz). The coefficients of φ are t, then 1 − t², −t(1 − t²), t²(1 − t²), …. The sum of their sizes up to zⁿ is 1 + 2t − tⁿ − tⁿ⁺¹. The conjecture says that these simple functions φ are always the best ones.

## The example by hand

**Step 1: a sum of sizes is enough.** Let w(z) = z and φ = φ₀ + φ₁z + φ₂z² + …. Then b₃ = φ₀a₃ + φ₁a₂ + φ₂a₁ + φ₃a₀. Choose each a_k = 1 or −1 such that all four terms are positive. Then b₃ = |φ₀| + |φ₁| + |φ₂| + |φ₃|.

**Step 2: the function.** Let φ(z) = (2 − 3z + 4z²)/(4 − 3z + 2z²). With x for the real part of z, a short calculation gives

|4 − 3z + 2z²|² − |2 − 3z + 4z²|² = 12 (1 − |z|²)(1 + |z|² − x).

For |z| < 1 this is positive, because x ≤ |z| < 1. So the denominator is never zero in the disc, and |φ| < 1.

**Step 3: the coefficients.** From φ · (4 − 3z + 2z²) = 2 − 3z + 4z² one gets, one after the other,

φ = 1/2 − (3/8) z + (15/32) z² + (69/128) z³ + ….

The sizes add up to (64 + 48 + 60 + 69)/128 = 241/128 = 1.8828. The signs are +, −, +, +, so f = 1 + z − z² + z³.

**Step 4: the conjectured bound.** The function 1 + 2t − t³ − t⁴ is concave for t ≥ 0. So it lies below its tangent at t = 3/5, which is 1159/625 + (7/125)(t − 3/5). For t ≤ 1 this is at most 1173/625 = 1.8768. This is less than 1.8828. (The exact maximum is 1.8546.)

## The answer

**Theorem.** (a) U_n > c_n for every n ≥ 3.
(b) √(n+1)/2 < U_n ≤ √(n+1) for every n ≥ 0.
(c) U_n/√(n+1) tends to 1.

So the number 3, which is the limit of the conjectured constants, is passed already for n = 19 by a very simple function: a polynomial of degree 19 with all coefficients ±1 whose size on the unit circle is at most √40 = 6.32. Divide it by √40. The sizes of the coefficients add up to 20/√40 = √10 = 3.16.

| n | conjecture c_n | example on this page | computed, not proved | √(n+1) |
|---|---|---|---|---|
| 1 | 1.2500 | | 1.2500 | 1.4142 |
| 2 | 1.6311 | | 1.6311 | 1.7321 |
| 3 | 1.8546 | 1.8828 | 1.9176 | 2.0000 |
| 4 | 2.0055 | 2.0527 | 2.1718 | 2.2361 |
| 5 | 2.1159 | 2.1948 | 2.3150 | 2.4495 |
| 6 | 2.2010 | 2.3864 | 2.5880 | 2.6458 |
| 8 | 2.3248 | 2.5003 | 2.9809 | 3.0000 |
| 10 | 2.4116 | 2.5974 | 3.2735 | 3.3166 |
| 19 | 2.6157 | 3.1623 | | 4.4721 |
| 39 | 2.7718 | 4.4721 | | 6.3246 |

The column "computed" has the best values of a numerical search in floating point. They suggest how large U_n is, but they prove nothing, and a longer search may find larger values. (For n = 10 an earlier search had stopped at 3.1871.) No choice of w gave a larger value than w(z) = z in these searches. For n = 8 and 10 the searches over w were short, so there this says little.

## What is known and what is added

- **From the paper of 1991:** the question, the cases n = 0, 1, 2, and the conjecture.
- **The upper bound √(n+1) is not ours.** It follows in one line from the inequality |b₀|² + … + |b_n|² ≤ |a₀|² + … + |a_n|². For subordinate functions this goes back to J. E. Littlewood (1925) and W. Rogosinski (1943). For quasi-subordinate functions it is Lemma 4 of Suk-Young Lee, *Quasi-subordinate functions and coefficient conjectures*, Journal of the Korean Mathematical Society 12 (1975), 43–50 (free at the [journal](https://jkms.kms.or.kr/journal/list.html?s_v=12&s_n=1&sort=book_Seq&TG=vol&pn=vol&year=1975); we read it). Whether it is already in the paper of M. S. Robertson (1970), we do not know, because we could not open that paper. S. Ponnusamy, R. Vijayakumar and K.-J. Wirths ([arXiv:1909.00780](https://arxiv.org/abs/1909.00780)) derive a similar inequality from the proof of Rogosinski. PROOF.md has a short proof.
- **The order √n is not surprising for specialists.** With w(z) = z the question is about the sum |φ₀| + … + |φ_n| for functions with |φ| ≤ 1. Sums of this kind belong to the circle of H. Bohr's theorem. E. Bombieri and J. Bourgain ([2004](https://doi.org/10.1155/S1073792804143444)) studied the largest value of Σ |φ_k| rᵏ for r → 1, and by the review in zbMATH it is below 1/√(1 − r²) for r > 1/√2. The review does not mention finite sums. The polynomials with coefficients ±1 are due to M. J. E. Golay, H. S. Shapiro and W. Rudin. J.-P. Kahane ([1980](https://doi.org/10.1112/blms/12.5.321)) proved that there are polynomials with coefficients of size 1 that are almost constant on the unit circle, and part (c) also follows from this. For polynomials φ of degree at most n the largest sum is known as the Sidon constant of {0, 1, …, n}. S. Neuwirth ([arXiv:2603.28229](https://arxiv.org/abs/2603.28229)) reports that it is at most √n (D. J. Newman), with equality exactly for n = 1, 2 and 4 (H. S. Shapiro, 1951), and shows that for n = 3 it lies between 5/3 and √3 = 1.7321. So our question has larger values than the one for polynomials: the function φ of the example above is not a polynomial, and it gives 1.8828. We cite the papers of 2004 and 1980 from a review and from general knowledge, not from their text.
- **Not found elsewhere:** that the conjecture of 1991 is false, and the examples for n = 3 to 18.
- **Not answered:** the exact value of U_n for any n ≥ 3, and whether w(z) = z is always the best choice.

This is a small result: the answer to a question at the end of a short paper, with known tools.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- OpenCitations: 24 entries, that is 23 different papers, that cite the paper of 1991. For four of them we also read the review or summary, for the other 19 only the title. For the paper of Robertson (1970) OpenCitations has 100 entries; we read the titles;
- zbMATH: the 23 papers that a search in the reference lists gives for "Owa" and "quasi-subordinate". We read the reviews and summaries, as far as zbMATH shows them (for seven it does not). All treat bounds for the first coefficients in special classes of functions, and none mentions the conjecture. The review of the paper of 1991 mentions "some conjecture" without an answer. We also went through the titles of about 40 papers on quasi-subordination, among them a later one by O. Altintas and S. Owa (1992), which treats other questions;
- DataCite: records on quasi-subordination and on sums of absolute values of coefficients;
- one extended web search for the conjecture and an answer to it;
- our own list of results, and public lists of recent proofs made with AI.

**Not read, and close to the question:**

- He Chengqi, *A coefficient extremum in quasi-subordinate functions*, Fudan Journal (Natural Science) 19 (1980), 164–170. zbMATH has no review. By its title it may treat the best constant in the same or in a similar problem. The paper of 1991 does not cite it.
- H. S. Shapiro, *Extremal problems for polynomials and power series*, Master's thesis, Massachusetts Institute of Technology, 1951, [hdl:1721.1/12198](https://hdl.handle.net/1721.1/12198). By the paper of Neuwirth its Chapter 3 treats the sum of the sizes of the coefficients for polynomials. By its title it may also treat power series, and this would be our question for w(z) = z. The thesis is open to readers, but the server refused our program.
- M. S. Robertson, *Quasi-subordination and coefficient conjectures*, Bulletin of the American Mathematical Society 76 (1970), 1–9, [doi:10.1090/S0002-9904-1970-12356-4](https://doi.org/10.1090/S0002-9904-1970-12356-4). It is open to readers, but not to our program. A second paper, *Quasi-subordinate functions*, is in the volume Mathematical Essays Dedicated to A. J. Macintyre (1970), 311–330.

**Not searched:** GitHub, Crossref, MathSciNet and Chinese databases.

## Checking

```sh
sh check.sh        # less than a second, needs Python 3.9
```

[check.py](check.py) works with exact fractions. It checks the function φ and its coefficients, the tangents for the conjectured constants up to n = 18, the polynomials with coefficients ±1, and the upper bound for 150 random triples φ, w, f ([check.out](check.out)). At the end, seven false statements must be recognised as false ("planted errors" in the output). The folder [lean/](lean/) has parts (a) and (b) in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. The program for the numerical search is not included. [picture.py](picture.py) draws the picture.

## Use of AI

The examples, the proofs, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Ren, Owa and Fukui for the question.
