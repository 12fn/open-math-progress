# How large can the derivative be? Polynomials with nonnegative coefficients and the weight x^α exp(−x^s)

**In short.** Take a polynomial of degree n without negative coefficients. Measure its size by the integral of P(x)² · x^α exp(−x^s) over all x ≥ 0. The factor x^α exp(−x^s) is called the *weight*. How large can the derivative be, compared with the polynomial? G. V. Milovanović found the answer for s = 1 (1985). G. V. Milovanović and R. Ž. Đorđević (1986) proved it for s = 2 and conjectured it for all s ≥ 1. **The conjecture is true.**

- **The answer:** the worst case is always x or xⁿ, for every s ≥ 1, every α > −1 and every n. Below a certain α it is x, above it is xⁿ. (If the degree has to be exactly n, the quotient of x is approached and not reached.)
- **The condition s ≥ 1 is needed:** the authors asked only for s ≥ 1, and rightly so. For every s < 1 the formula fails for some α and n. For s = 1/2, α = 4, n = 3 the quotient of x² is larger than those of x and x³.
- **For s < 1** the worst case is still one of the powers x, x², …, xⁿ, but it can be one in the middle.
- **The reason:** one short inequality for the gamma function, which is right exactly up to the value that belongs to s = 1.

![Two charts of the quotient for the powers x, x², …, x¹⁰. Left, s = 3/2: the values fall and then rise, and the largest is at an end. Right, s = 1/2: the largest value is at x².](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is true. Proved by hand ([PROOF.md](PROOF.md)). The conjecture, its failure for s < 1, and the best constant for every s > 0 are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof. One AI session found a proof from a review of the paper. A second one read the paper itself, found that the conjecture is exactly the statement proved, gave a simpler proof and wrote this page and the Lean proof. A further AI session (also a Claude model) refereed the page on 24 December 2026. It read the paper, derived every step again, found no error in the proofs, and confirmed the numbers with its own program. It added Theorem 3 with its proof and its Lean proof; the directing session read this addition and found it correct. No human expert has checked the page. We found no earlier proof in the places searched, but a book of 2022 that could contain one was not read, see [prior work](#prior-work).

## The question, and an example by hand

For a polynomial P let ‖P‖² be the integral of x^α exp(−x^s) P(x)² over [0, ∞). We ask for the smallest number C with

‖P′‖² ≤ C ‖P‖² for all polynomials P of degree n without negative coefficients.

This number is called C_n(α; s). Such bounds for derivatives go back to A. A. Markov.

**The simplest case.** Let s = 1 and α = 0. The weight is e^(−x), and the integral of xⁱ e^(−x) is i!. Three polynomials of degree at most 2:

| P | ‖P‖² | P′ | ‖P′‖² | quotient |
|---|---|---|---|---|
| x | 2! = 2 | 1 | 1 | 1/2 |
| x² | 4! = 24 | 2x | 4 · 2! = 8 | 1/3 |
| x + x² | 2! + 2 · 3! + 4! = 38 | 1 + 2x | 1 + 4 + 8 = 13 | 13/38 = 0.342 |

The largest quotient is that of x, and indeed C_2(0; 1) = 1/2. If the degree has to be exactly 2, then x + εx² with a small ε > 0 comes as close to 1/2 as we like.

**Where the formula fails.** Let s = 1/2 and α = 4. The weight is x⁴ e^(−√x), and the integral of xⁱ x⁴ e^(−√x) is 2 · (2i + 9)!. So

- for x the quotient is 9!/13! = 1/17160,
- for x² it is 4 · 13!/17! = 1/14280,
- for x³ it is 9 · 17!/21! = 1/15960.

The middle one is the largest. So for n = 3 neither x nor x³ gives the best constant. This does not contradict the conjecture, which is about s ≥ 1.

## What was asked

**Gradimir V. Milovanović and Radosav Ž. Đorđević**, *An extremal problem for polynomials with nonnegative coefficients. II*, Facta Universitatis (Niš), Ser. Math. Inform. 1 (1986), 7–11, [PDF on the site of G. V. Milovanović](https://gradimirmilovanovic.prof/pdfs/RJ42.pdf). On page 10, after the case s = 2:

> "The case when s is an arbitrary positive number is more complicated. We state the following conjecture:
>
> Conjecture. Let s ≧ 1 and let α_n (> −1) be the unique root of the equation
>
> Γ((α+1)/s) / Γ((α+3)/s) = n² Γ((α+2n−1)/s) / Γ((α+2n+1)/s).
>
> The best constant C_n(α; s) is given by C_n(α; s) = H_2(α; s) for −1 < α ≦ α_n, and H_2n(α; s) for α_n ≦ α < +∞."

Here H_k(α; s) = (k²/4) Γ((α+k−1)/s) / Γ((α+k+1)/s). The left side of the equation is H_2, the quotient for x. The right side is H_2n, the quotient for xⁿ. In the quotation we changed only the layout of the formulas. In the printed definition of H_k (formula 2.3) a Γ is missing in the denominator, and H_k(α; k) stands for H_k(α; s). The lines around it and the case s = 2 show what is meant. For n = 1 both sides of the equation are the same, so the word "unique" makes sense only for n ≥ 2.

The conjecture stands again, as Conjecture 23, in a survey by G. V. Milovanović, *Extremal problems for restricted polynomial classes in L^r norm*, in: Approximation Theory, In Memory of A. K. Varma, Marcel Dekker, 1998, 405–432 ([PDF](https://gradimirmilovanovic.prof/pdfs/gvm-varm.pdf)). No proof is mentioned there.

## The answer

**Theorem 1.** The conjecture is true. For s ≥ 1, α > −1 and n ≥ 1, C_n(α; s) is the larger one of the numbers H_2 and H_2n. For n ≥ 2 the equation has exactly one root α_n > −1. The best constant is H_2 up to α_n and H_2n from α_n on.

**Theorem 2.** For every s with 0 < s < 1 there are α and n for which C_n(α; s) is larger than H_2 and H_2n.

**Theorem 3.** For every s > 0, α > −1 and n ≥ 1, C_n(α; s) is the largest of the numbers H_2, H_4, …, H_2n. These are the quotients of x, x², …, xⁿ.

**The idea of the proof.** The authors showed that C_n is at most the largest of the numbers H_2, H_3, …, H_2n. So we have to show that the largest one is at an end. Let k run through all real numbers from 2 to 2n, not only the whole ones. Then log H_k is a curve. It is enough that this curve bends upwards wherever it is level: then it can have a valley between the ends, but no peak. This follows from an inequality for ψ = Γ′/Γ, which is known (see [below](#what-is-known-and-what-is-added)):

(ψ(u+c) − ψ(u))² < 2 (ψ′(u) − ψ′(u+c)) for all u > 0 and 0 < c ≤ 2.

It is used with c = 2/s, so c ≤ 2 means s ≥ 1. For c > 2 it is false for large u. The proof writes both sides as infinite sums, compares the sums at u and at u + 1, and needs only fractions.

Theorem 3 has a shorter reason. The logarithm of H_k/k² is a convex function of k, for every s > 0: its curve bends upwards everywhere. So a product of x^j and x^k never counts for more than the better one of the two powers ([PROOF.md](PROOF.md), Section 7).

## Some values of the threshold α_n

| n | s = 1 | s = 3/2 | s = 2 | s = 3 | s = 4 |
|---|---|---|---|---|---|
| 2 | 0.590667 | −0.078266 | −0.333333 | −0.521109 | −0.589491 |
| 3 | 0.581138 | −0.219054 | −0.500000 | −0.687366 | −0.750000 |
| 5 | 0.573384 | −0.381274 | −0.666666 | −0.827009 | −0.873724 |
| 10 | 0.567497 | −0.565643 | −0.818181 | −0.926689 | −0.952609 |
| 100 | 0.562149 | −0.890302 | −0.980198 | −0.996384 | −0.998415 |

The numbers are cut after six decimal places. The columns for s = 1 and s = 2 are known from the papers of 1985 and 1986. The value for n = 3 and s = 4 is exactly −3/4.

## What is known and what is added

- **Known:** A. K. Varma (Proc. Amer. Math. Soc. 83 (1981), 107–112, [doi:10.2307/2043903](https://doi.org/10.2307/2043903)) asked the question for s = 1 and answered it for some α. G. V. Milovanović (Proc. Amer. Math. Soc. 94 (1985), 423–426, [doi:10.2307/2045227](https://doi.org/10.2307/2045227)) answered it for s = 1 and all α. The case s = 2, the bound by the largest H_k for all s > 0, and the conjecture are in the paper of 1986.
- **Not found elsewhere:** the proof for all s ≥ 1, the failure for every s < 1, and Theorem 3.
- **Not answered:** for s < 1, which of the powers x, x², …, xⁿ is the worst one. Theorem 3 gives the best constant as the largest of n explicit numbers, but no thresholds for α.

This is a small result about one family of weights. The inequality for ψ is known: it is contained in a theorem of F. Qi and B.-N. Guo (*Complete monotonicity of divided differences of the di- and tri-gamma functions with applications*, Georgian Math. J. 23 (2016), 279–291, [doi:10.1515/gmj-2016-0004](https://doi.org/10.1515/gmj-2016-0004)). We read the preprint, [arXiv:0903.3071](https://arxiv.org/abs/0903.3071), Theorem 1. Their theorem gives even smaller constants, with ≤ in place of <: the factor 2 can be replaced by 1 for c ≤ 1, and by c for 1 ≤ c ≤ 2. The proof given here is elementary. The preprint does not mention the conjecture of 1986.

## Prior work

**The search (24 December 2026).** We found no proof in these places:

- the paper of 1986 itself, and on the author's site the parts I, III and IV of the series, the paper of A. Guessab, G. V. Milovanović and O. Arino (1988), and surveys of 1987, 1994, 1998, 1999, 2002 and 2022. Only the survey of 1998 states the conjecture. The scanned ones were searched by text recognition;
- the list of 362 journal papers on that site, by words in the titles;
- zbMATH: papers with these words in the title, and papers that cite the series. The nearest ones are by A. Guessab (Facta Univ. (Niš), Ser. Math. Inform. 5 (1990), 37–43) and W. Chen (Trans. Amer. Math. Soc. 347 (1995), 2161–2167, [doi:10.2307/2154929](https://doi.org/10.2307/2154929)), of which we read only the summaries. W. Chen poses the problem for any weight and solves three cases. The weight of this page on [0, ∞) is among them only for s = 1. No review of these papers has a statement like Theorem 3;
- DataCite, and public lists of recent proofs made with AI;
- one extended web search.

**Not read, and a proof could be there:** the book *Extremal Problems and Inequalities of Markov–Bernstein Type for Algebraic Polynomials* by R. B. Gardner, N. K. Govil and G. V. Milovanović (Academic Press, 2022). It treats exactly this subject, and one of its authors is an author of the conjecture. So it is the likeliest place of an earlier proof. Also not read: the book *Topics in Polynomials* by G. V. Milovanović, D. S. Mitrinović and Th. M. Rassias (World Scientific, 1994), which is older than the survey of 1998, and the article of A. Ivić on the work of G. V. Milovanović (2011). **Not searched:** GitHub and Crossref.

## Checking

```sh
sh check.sh             # about five seconds, needs Python 3.9
```

[check.py](check.py) tests the formulas and does not prove the theorem. It works with exact fractions where the gamma function allows it. Elsewhere it encloses every number between two bounds. It checks the examples, the key inequality for finite sums, 3840 random polynomials, 3640 cases of "the largest H_k is at an end", the table and four examples with s < 1 ([check.out](check.out)). At the end, four false statements must be recognised as false. The folder [lean/](lean/) has the proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. Not in Lean are the table, the examples, and what PROOF.md says about the polynomials that reach the bound, about exact values of α_n, and about the limit c ≤ 2 in the key inequality. [picture.py](picture.py) draws the picture.

## Use of AI

The proofs, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Milovanović and Đorđević for the conjecture.
