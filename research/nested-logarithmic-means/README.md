# A mean of two means that stays just above the logarithmic mean

**In short.** A mean of two positive numbers is a value between them, for example the arithmetic mean (a + b)/2. The *logarithmic mean* is (a − b)/(ln a − ln b). It has a version with a weight v, called L_v. S. Furuichi and M. Eghbali Amlashi (2022) took the two weighted means with weights v and 1 − v, and then the logarithmic mean of these two. In their computations the result was never smaller than the logarithmic mean of a and b. They conjectured that this is always so.

**The conjecture is true.** The two sides are equal only if a = b or v is 0, 1/2 or 1. The proof takes about a page: the derivative of one function turns out to be a product of positive factors.

![Two panels for a = 10 and b = 1. Left: other bounds lie far from L(a,b) for most weights v, the nested logarithmic mean almost touches it. Right: the difference, enlarged. It is positive except at v = 0, 1/2 and 1.](picture.svg)

> **Status (24 December 2026):** proved by hand ([PROOF.md](PROOF.md)), and the conjecture as printed is checked in [Lean 4](lean/README.md), with the cases of equality and both sharper chains below. One AI session found the proof. A second one checked it, with symbolic identities and 20,000 random cases. Another session refereed this page, the proof and the Lean statements, with its own programs, and found no gap. No human expert has checked it. We found no earlier proof in the places searched, see [prior work](#prior-work).

## Where the logarithmic mean occurs

In a heat exchanger a warm and a cold fluid flow along the same wall. Let the difference of their temperatures be 10 degrees at one end and 1 degree at the other. In the standard model it changes exponentially along the wall. Its average is then not (10 + 1)/2 = 5.5 degrees but

L(10, 1) = (10 − 1)/(ln 10 − ln 1) = 9/2.302585 = **3.9087** degrees.

Engineers call this the logarithmic mean temperature difference. In general L(a,b) is the average of the curve a^t b^{1−t} for t from 0 to 1. The curve starts at b and ends at a.

The weighted mean L_v cuts this curve at t = 1 − v. It takes the average of each part. The part near a gets the weight 1 − v, the part near b gets the weight v. For v = 0 the result is a, for v = 1 it is b, and for v = 1/2 it is L(a,b).

## An example with a calculator

Take a = 10, b = 1 and v = 1/4. Then (1 − v)/v = 3 and v/(1 − v) = 1/3. The powers are 10^{3/4} = 5.623413 and 10^{1/4} = 1.778279.

- L_{1/4} = [3 · (10 − 5.623413) + (1/3) · (5.623413 − 1)] / 2.302585 = 14.670898/2.302585 = **6.37149**
- L_{3/4} = [(1/3) · (10 − 1.778279) + 3 · (1.778279 − 1)] / 2.302585 = 5.075411/2.302585 = **2.20422**
- The logarithmic mean of these two is (6.37149 − 2.20422)/ln(6.37149/2.20422) = 4.16727/1.06146 = **3.92598**

This is larger than L(10, 1) = 3.90865. The difference is 0.0173, as in example (19) of the paper.

The arithmetic mean of 6.37149 and 2.20422 is 4.28786. It is much further away.

## The statement

For a, b > 0 and 0 ≤ v ≤ 1 let L(a,b) = (a − b)/(ln a − ln b), L(a,a) = a, and

L_v(a,b) = [ (1−v)/v · (a − a^{1−v} b^v) + v/(1−v) · (a^{1−v} b^v − b) ] / (ln a − ln b),

with the limits L_0 = a, L_1 = b and L_v(a,a) = a.

**Theorem.** L(a,b) ≤ L(L_v(a,b), L_{1−v}(a,b)). Equality holds only if a = b or v is 0, 1/2 or 1.

**The idea.** Write a and b as e^x and e^{−x}, after taking out a common factor. The claim becomes Φ(x) > 0 for a function that tends to 0 for x → 0. The derivative of Φ is a product. Two of its factors are not obviously positive. But they start at 0, and their own derivatives are positive.

**The sharper chain.** The authors expected that the conjecture would sharpen two of their inequalities, the first ones in (24) and (25). It does. With A(p,q) = (p + q)/2 and A_v(a,b) = (1 − v)a + vb,

- L(a,b) ≤ **L(L_v, L_{1−v})** ≤ A(L_v, L_{1−v}),
- L(a,b) ≤ **L(L_v, L_{1−v})** ≤ L(A_v, A_{1−v}).

In both lines the term in the middle is added. For a = 10, b = 1 and v = 1/4 the first line reads 3.9087 ≤ 3.9260 ≤ 4.2879, and the second one 3.9087 ≤ 3.9260 ≤ 5.1781.

## What was asked

**S. Furuichi, M. Eghbali Amlashi**, *More results on weighted means*, J. Math. Inequal. 16 (2022), 1645–1659, [doi 10.7153/jmi-2022-16-107](https://doi.org/10.7153/jmi-2022-16-107). At the end of Section 3, page 1657:

> "We close this paper with the following conjecture. From (19) and several numerical computations indicate that the inequality seems to be true
>
> L(a,b) ≤ L(L_v(a,b), L_{1−v}(a,b)), a, b > 0, 0 ≤ v ≤ 1. (36)
>
> However we have not proven this inequality due to its complicated computations, and we also have not found any counter-examples. If the conjectured inequality (36) will be shown, then it will give a tight inequality for the first inequalities in (24) and (25)."

Here (19) is the example L(L_{1/4}(10,1), L_{3/4}(10,1)) − L(10,1) ≃ 0.0173327. We used the journal version. The arXiv version (2111.01128) has the same conjecture.

## What is known and what is added

- **Known:** the inequalities (24) and (25) without the middle term, and G(L_v, L_{1−v}) ≤ L(a,b) for the geometric mean G, which is (29). All three are proved in the paper. The weighted mean L_v is due to R. Pal, M. Singh, M. S. Moslehian and J. S. Aujla (2016).
- **Added here:** the proof of (36), the cases of equality, and the size of the gap if a is close to b. The relative gap is then about w²(1 − w²)(ln(a/b))⁴/960, with w = 1 − 2v.

It is a small result. An expert may find the proof easy.

## Prior work

**The search (24 December 2026).** We found no earlier proof in these places:
- DataCite: ten records with the name Furuichi and "logarithmic mean", among them the paper itself, and seven records for "weighted logarithmic mean". No title or abstract among them mentions the conjecture or a nested mean;
- zbMATH: 16 papers since 2022 with "logarithmic mean" in the title. We read only the titles, and not all of them are shown;
- five extended web searches. They gave the paper itself and other papers on weighted means, but nothing on (36);
- the later paper of the same authors, *On bounds of logarithmic mean and mean inequality chain*, Math. Inequal. Appl. 27 (2024), 379–399, [doi 10.7153/mia-2024-27-27](https://doi.org/10.7153/mia-2024-27-27). We searched its text for words and did not read it in full. It does not mention the conjecture;
- our own list of results, and public lists of recent proofs made with AI. They have an entry on another question from this later paper, but none on (36).

**Not done:** we used no citation index. So a paper that cites the article of 2022 and proves (36) could have been missed. Crossref and GitHub were not searched.

**A related paper:** S. Furuichi, K. Yanagi, H. R. Moradi, *Mathematical inequalities on some weighted means*, J. Math. Inequal. 17 (2023), 447–457, arXiv 2110.06493, is about the same weighted means. A word search in its text finds no conjecture and no nested mean of this kind.

## Checking

One AI session found the proof and tested it. A second session checked it with its own symbolic calculation and 20,000 random cases of its own. A third session proved every step again by hand, compared the quotations with the journal version, found a shorter argument for the two positive factors, and wrote the Lean file and this page. A fourth session refereed the page: it derived every formula again with its own program, compared the Lean definitions with the paper, planted 15 errors in copies of check.py (all were caught), and corrected the report on the search. There has been no peer review.

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

[check.py](check.py) checks the identities and derivatives of the proof exactly, as identities between polynomials. It computes both sides of (36) with 80 digits in 2256 cases, and tests the two chains, the formulas and the size of the gap ([check.out](check.out)). Planted errors must be caught. The numerical cases are tests, not a proof. [picture.py](picture.py) draws the picture. The [Lean file](lean/README.md) has its own check.

## Use of AI

The proof, the Lean file, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Furuichi and Eghbali Amlashi for the conjecture.
