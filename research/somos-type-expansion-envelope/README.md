# Partial sums that jump over the true value at every step

**In short.** Some series are useful although they do not converge: one stops after a few terms and has a good approximation. It is even better if one knows on which side of the true value each partial sum lies. X.-S. Ma and C.-P. Chen (2018) conjecture this for a series that belongs to the generalized Euler constant function γ(z) at z = 1/m, for m = 2, 3, 4, …. A. Xu (2019) conjectures it for some z between 0 and 1.

**Both conjectures are right in substance.** The partial sums lie above and below the value in turn, and the error is always smaller than the first term that is left out. This holds for every z between 0 and 1 and from the first term on. The proof takes a page and is elementary.

**One correction.** For odd m the formula of Ma and Chen is true as printed. For even m the two sides are printed in the wrong order. This is a slip: the authors' own results for m = 2 and m = 4 have the right order.

![Partial sums for m = 2 and x = 10, up to the last index J from 2 to 12. For even J they lie above the true value, for odd J below it. The distance is smallest near J = 7 and then grows.](picture.svg)

> **Status (24 December 2026):** proved by hand ([PROOF.md](PROOF.md)), and the theorem and both conjectures are checked in [Lean 4](lean/README.md). One more AI session refereed the text, both proofs and the Lean statements. It found no gap; its corrections are included. No human expert has checked it. H.-Q. Tang and A.-M. Xu proved the bounds with the sums up to 1/x^6 and 1/x^7 for M = 2 and all z in 2020. We found no earlier proof of the general statements in the places searched. **Two papers that we could not find may be relevant**, see [prior work](#prior-work).

## An example by hand

Take m = 2 and n = 1. We want

V = Σ_{k≥2} (1/2)^{k−2} (1/k − ln((k+1)/k)).

This is 2(γ(1/2) − γ_1(1/2)). For k ≥ 2 the number 1/k − ln((k+1)/k) lies between 0 and 1/(2k²) ≤ 1/8. So 0 < V < 1/8 · (1 + 1/2 + 1/4 + …) = 1/4.

The recursion of Ma and Chen gives a_2 = 1 and a_3 = −8/3. With x = n + 1 = 2 the first two partial sums are

S_2 = 1/2² = **1/4**, S_3 = 1/4 − (8/3)/2³ = **−1/12**.

So S_3 < V < S_2: the longer sum is below, the shorter one above. The formula as printed asks for S_2 < V < S_3, that is 1/4 < V < −1/12. This cannot be true for any V. The exact value is V = 0.127547….

The numbers a_j do not depend on n. For larger n the sums become very good:

| x = n + 1 | S_2 | S_3 | S_4 | S_5 | S_6 | value |
|---|---|---|---|---|---|---|
| 2 | 0.250000 | −0.083333 | 0.635417 | −1.439583 | 6.044792 | 0.127547 |
| 10 | 0.010000 | 0.007333 | 0.008483 | 0.007819 | 0.008298 | 0.008085 |
| 50 | 0.00040000 | 0.00037867 | 0.00038051 | 0.00038029 | 0.00038032 | 0.00038032 |

For x = 2 the sums soon get worse. But they still lie above and below the value in turn.

## The statements

Let 0 < z < 1, let M ≥ 2 be an integer and x > 0 real. Let

R(x) = Σ_{i≥0} z^i { 1/(x+i) − ln(1 + 1/(x+i)) − Σ_{j=2}^{M−1} (−1)^j/(j (x+i)^j) },

and let a_M, a_{M+1}, … be the coefficients of its expansion in powers of 1/x. They are given by a recursion, see [PROOF.md](PROOF.md#1-the-theorem). Let S_J = a_M/x^M + … + a_J/x^J.

1. **For all J ≥ M − 1, S_J > R(x) if J is even and S_J < R(x) if J is odd. And |R(x) − S_J| < |a_{J+1}|/x^{J+1}.**
2. **Ma and Chen, Conjecture 3.1** (z = 1/m, M = m, x = n + 1): let 2N ≥ m − 1, since for smaller N both sums are empty. For odd m it is true as printed. For even m it is true with the two sides exchanged, and false as printed for every n. An order that is right for every m ≥ 2 is

   m^{−n} S_{2N+1} < γ(1/m) − γ_n(1/m) − Σ_{k≥n+1} Σ_{j=2}^{m−1} (−1)^j/(j m^{k−1} k^j) < m^{−n} S_{2N}.

3. **Xu, Remark 3.2** (M = 2, x = N): Theorem 3.1 of Xu is true for every positive integer N, and this for every z in (0, 1), not only for some z.

**The idea.** The coefficients a_j have alternating signs. The remainders of ln(1 + t) and of (1 + t)^{−k} after n terms of their power series have alternating signs, too. Everything is built from these three facts, and the signs never work against each other.

## What was asked

- **X.-S. Ma, C.-P. Chen**, *Inequalities and asymptotic expansions related to the generalized Somos quadratic recurrence constant*, J. Inequal. Appl. 2018:147, [doi 10.1186/s13660-018-1741-8](https://doi.org/10.1186/s13660-018-1741-8). After Remark 3.3: "In view of (1.14), (3.11), (3.8), and (3.10), we pose the following conjecture. **Conjecture 3.1** For any positive integer m ≥ 2, we have

  (−1)^m/m^n Σ_{j=m}^{2N} a_j/(n+1)^j < (−1)^m { γ(1/m) − γ_n(1/m) − Σ_{k=n+1}^{∞} Σ_{j=2}^{m−1} (−1)^j/(j · m^{k−1} k^j) } < (−1)^m/m^n Σ_{j=m}^{2N+1} a_j/(n+1)^j, (3.12)

  with the coefficients a_j given in (2.3)."

- **A. Xu**, *Approximations of the generalized-Euler-constant function and the generalized Somos' quadratic recurrence constant*, J. Inequal. Appl. 2019:198, [doi 10.1186/s13660-019-2153-0](https://doi.org/10.1186/s13660-019-2153-0). Theorem 3.1 gives a lower bound for γ(z) − γ_{N−1}(z) if N ≥ −c_{2p+3}(z)/c_{2p+2}(z), and an upper bound if N ≥ −c_{2q+2}(z)/c_{2q+1}(z). Remark 3.2: "In Theorems 3.1 and 3.4, the conditions for N are sufficient but not necessary. It is possible to relax the conditions for N. Even we conjecture that, for some fixed z ∈ (0,1), Theorem 3.1 is true for any positive integer N."

We read both papers as text on the web, not as PDF. The formulas are copied from there into plain characters.

**About the printed order.** The conjecture is modelled on four results in the paper by Ma and Chen: (1.14), quoted there from Chen and Han, for m = 2, (3.11) for m = 3, and (3.8) and (3.10) for m = 4. In all four the sum that ends with an even power is the upper bound. All four agree with our theorem. The factor (−1)^m in (3.12) turns this around when m is odd, and there the printed order takes it into account. When m is even, the factor changes nothing, and the two sides should have stayed as in (1.14), (3.8) and (3.10).

## What is known and what is added

- **Known:** the expansion, the recursions, and the cases m = 2, 3, 4 with a few terms (Chen and Han; Ma and Chen). The signs of the coefficients for M = 2, and both bounds for large N (Xu). Corollaries 4.4 and 4.5 of Xu have bounds of this kind for all N, but for other expansions: one of the logarithm of the generalized Somos constant, and one of γ(z) that does not use γ_n(z).
- **Known for two orders:** H.-Q. Tang, A.-M. Xu, *On a general inequality related to the generalized-Euler-constant function*, J. Math. Inequal. 14 (2020), 601–609, [doi 10.7153/jmi-2020-14-38](https://doi.org/10.7153/jmi-2020-14-38). Theorem 2.1 there is our statement 1 for M = 2, J = 6 and J = 7, for all z in (0, 1) and all x = n + 1 ≥ 2. So Theorem 3.1 of Xu with p = q = 3 was known without a condition on N, except for N = 1.
- **Classical:** the method. Expansions of integrals like (4) in [PROOF.md](PROOF.md#4-a-second-proof-with-an-integral) are known to lie around their value. The step-by-step proof in Section 2 extends the method that Ma and Chen use for m = 4, and Tang and Xu for M = 2.
- **Added here:** the proof for all m, all z in (0, 1), all orders and all x > 0, the bound for the error, and the correction for even m. Apart from the cases above, we found no earlier proof for these.

An expert may find this easy once the question is asked in the right way.

## Prior work

**The search (24 December 2026).** We found no earlier proof of the general statements in the places searched:
- zbMATH, "Somos quadratic recurrence constant": 20 records, and "generalized-Euler-constant function": 27 records, titles and the summaries that are shown. The paper of Tang and Xu is among the 27;
- OpenCitations and Europe PMC, papers that cite Ma and Chen: the paper of Xu, B. Zhang and C.-P. Chen (J. Inequal. Appl. 2018:266, other expansions, the conjecture is not mentioned), and A. Xu (Int. J. Number Theory 15 (2019), 2043–2055, not read). For Xu there is one, on another recursion. These lists are not complete: the paper of Tang and Xu is missing;
- DataCite: "generalized-Euler-constant function" or "Somos quadratic recurrence" in the title or the abstract, three records, all on other questions. A query for envelopes of such expansions gave no record. A query with the names Ma and Chen got no answer from the server;
- fifteen web searches, and public lists of results by other AI-assisted projects.

**Not found, and it could matter:** H. Yan, Q. Zhang, A. Xu, *A note on inequalities related to the generalized Somos quadratic recurrence constant*. The paper of Xu cites it as "Submitted", for inequalities in the cases m = 3 and m = 4. Its title is close to our subject. We found no trace of a published version and do not know what it contains.

**Also not found, and it could matter:** S.-W. Xu, C.-P. Chen, *Padé approximant related to asymptotics for Somos' quadratic recurrence constant*, listed as April 2026. We saw only the title, in search results. C.-P. Chen is an author of the conjecture of 2018.

**Not read, and it could matter:** C.-P. Chen, X. Zhang, *Estimate of Somos' quadratic recurrence constant*, J. Adv. Math. Stud. 15 (2022), 262–267. By its summary it is about the constant itself. arXiv, Crossref and GitHub were not searched.

## Checking

One AI session found the result, with the proof by an integral. The main session read these notes and tested 600 cases with its own program. A third session proved every step again, compared the quotations with the stored texts, found the elementary proof in Section 2, wrote the Lean file and this page. A fourth session refereed the page: both proofs again by hand, 3240 cases with its own program, the Lean definitions against the two papers, and all quotations and numbers. It found no gap in the proofs. It added the paper of Tang and Xu, which we had missed, and smaller corrections. There has been no peer review.

```sh
sh check.sh        # about a second, needs Python 3.9
```

[check.py](check.py) computes the coefficients as exact fractions, compares them with the printed ones, and tests the theorem in 3744 cases with rigorous bounds for the value ([check.out](check.out)). It tests both orders of (3.12) for m = 2 to 9, and the steps of the proof. Planted errors must be caught. These are tests of single cases, not a proof. [picture.py](picture.py) draws the picture. The [Lean file](lean/README.md) has its own check.

## Use of AI

The proofs, the Lean file, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Ma and Chen, and Xu, for the expansion and the conjectures.
