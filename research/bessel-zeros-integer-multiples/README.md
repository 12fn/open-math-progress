# Twice a zero of a Bessel function can be a zero again

**In short.** The Bessel function J_ν oscillates like a wave and has infinitely many positive zeros. C.-H. Hsu and C.-R. Yang (2016) discuss this conjecture: if ν ≥ 1 and θ is a zero of J_ν, then none of the multiples 2θ, 3θ, 4θ, … is a zero. In their paper ν is a real number. **For real ν the conjecture is false.** For every integer L ≥ 2 there is an order ν > 3/2 such that θ and Lθ are both zeros. The orders for which this happens are rare in one sense and common in another: there are only countably many, but they lie arbitrarily near to every number ν ≥ 1/2.

For integer orders ν = 1, 2, 3, … the question stays open. The two theorems that the authors prove are not contradicted.

![Two rising curves over the order ν from 1 to 5: twice the first zero, and the third zero. At ν = 1 twice the first zero is smaller, at ν = 5 it is larger. The curves cross at ν = 3.23837, where θ = 6.67092 and 2θ = 13.34183 are both zeros.](picture.svg)

> **Status (24 December 2026):** both theorems are proved by hand ([PROOF.md](PROOF.md)). The example for L = 2 is proved with exact arithmetic. Nothing is in Lean. No human expert has checked it. We found no earlier answer in the places searched. The paper from which the conjecture is quoted was not read, see [prior work](#prior-work).

## An example with tones

The zeros behave like the tones of an instrument. A string has the tones 1, 2, 3, 4, …: the second tone is exactly twice the first. For J_ν with ν ≥ 1 the conjecture says: no tone is ever an exact multiple of a lower tone.

Look at the first and the third tone.

| order ν | first zero | twice the first zero | third zero |
|---|---|---|---|
| 1 | 3.8317 | 7.6634 | 10.1735 |
| 3 | 6.3802 | 12.7603 | 13.0152 |
| **3.23837** | **6.67092** | **13.34183** | **13.34183** |
| 4 | 7.5883 | 15.1767 | 14.3725 |

For ν = 1 twice the first zero is smaller than the third zero. For ν = 4 it is larger. The zeros change continuously with ν. So somewhere in between the two are equal. There the third tone is exactly twice the first one.

This is the whole idea. The proof for all L uses it at two places where nothing has to be computed: at ν = 3/2, where the zeros are the roots of tan x = x, and for very large ν, where the zeros that we need all lie between ν and 2ν.

## The statements

Let ν > 0 be real.

1. **For every integer L ≥ 2 there is an order ν > 3/2 such that J_ν(θ) = J_ν(Lθ) = 0, where θ is the first positive zero.**
2. **The set of all such orders** (for any L ≥ 2 and any zero θ) **is countable, and it is dense in [1/2, ∞).**
3. **Example for L = 2:** an order ν between 3.2383692821 and 3.2383692822, with θ = 6.670915426….

Some orders where L times the first zero is a zero, computed:

| L | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|
| ν | 3.23837 | 3.12034 | 2.16058 | 2.36311 | 1.95998 | 2.12446 |
| θ | 6.67092 | 6.52719 | 5.33864 | 5.59279 | 5.08480 | 5.29310 |

## What the paper proves, and what stays open

- **Theorem 1 of the paper** says that the conjecture is true if θ is sufficiently large. The printed proof keeps ν and L fixed, so "sufficiently large" depends on them. This is not contradicted.
- **Theorem 2 of the paper** says that the conjecture is true for ν = 3/2, 5/2, 7/2, …. This is not contradicted either.
- **Open:** integer orders, and rational orders that are not half of an odd integer. We did not settle them and did not find them settled. Two conjectures of other authors would imply that there is no such coincidence, see [prior work](#prior-work).

**Why the question was asked.** The authors study a column of gas under gravity, with the pressure law P = Aρ^γ, 1 < γ ≤ 2. The order is ν = 1/(γ − 1), and the zeros give the frequencies of small oscillations. If twice a zero is a zero, then one frequency is exactly twice another. This is a resonance, and the second step of their expansion has to treat it as a special case. Our example has γ = 1.30880. For γ = 5/3 and γ = 7/5 (ν = 3/2 and ν = 5/2) Theorem 2 of the paper excludes it. For γ = 4/3 (ν = 3) the question is open. We do not claim that the solutions fail to exist at a resonance.

## Prior work

- **The source:** Cheng-Hsiung Hsu, Chi-Ru Yang, *Zeros' distribution of the first kind Bessel functions*, Differ. Equ. Appl. 8 (2016), 377–384, [doi 10.7153/dea-08-20](https://doi.org/10.7153/dea-08-20). The conjecture is on page 378: "Let ν ⩾ 1 and θ be a positive zero of the first kind Bessel function J_ν(z). Then J_ν(Lθ) ≠ 0 for any integer L ⩾ 2."
- **Where it comes from:** the authors quote it from C.-H. Hsu, S.-S. Lin, C.-R. Yang, *Smooth solutions of one-dimensional compressible Euler equation with gravity*, J. Differential Equations 260 (2016), 708–732, page 719. **We did not read this paper.** The conjecture may have more conditions there, for example on ν. This must be compared.
- **Classical tools:** the zeros as functions of the order, and McMahon's expansion, are in G. N. Watson, *A Treatise on the Theory of Bessel Functions*. The needed facts are proved in [PROOF.md](PROOF.md).

**The search (24 December 2026).** We found no earlier answer in the places searched:
- DataCite, titles or descriptions with "Hsu" and "Yang": 1426 records, because both names are common. We looked only at the first 25. None has to do with Bessel functions. So this query says very little;
- DataCite, recent titles about zeros of Bessel functions, one query in zbMATH, three web searches, and public lists of results by other AI-assisted projects.

**Two papers on the zeros of one Bessel function.** We read the parts that concern our question. Neither paper mentions the conjecture of Hsu and Yang, and neither settles it for any integer order. The details are in [PROOF.md](PROOF.md#6-what-is-open).
- S. Fischler, T. Rivoal, *Zeros of E-functions and of exponential polynomials defined over Q̄*, [arXiv 2503.20345](https://arxiv.org/abs/2503.20345), 2025. It says nothing directly about ratios of zeros. But its Conjecture 1.10, if true, would imply the conjecture of Hsu and Yang for all rational orders ν ≥ 1. Its results under Schanuel's conjecture are about ν = 3/2, 5/2, …. There Theorem 2 of the source needs no assumption.
- G. Binyamini, A. Kiro, G. Kozma, J. Pila, *Counting Bessel zeros and applications*, [arXiv 2610.28477](https://arxiv.org/abs/2610.28477), October 2026. By its Theorem 1.2, pairs of zeros (θ, Lθ) are rare for every fixed order ν ≠ 1/2. This does not exclude a single pair. For one fixed L and ν ≥ 1, Theorem 1 of the source already says more: there are only finitely many. Its Conjecture 8.4, if true, would exclude all pairs for integer orders.

**Not read, and it could matter:** the paper of 2016 in J. Differential Equations, and the papers that cite it or the source.

arXiv, Crossref and GitHub were not searched. The proof is short and uses standard tools, so an expert may find it obvious.

## Checking

One AI session found the example and the dense set of orders. A second one refereed it and gave the short proof for every L. A third one proved every step again, wrote out the uniform version of McMahon's expansion, made the proof of the example independent of the numbering of the zeros, and wrote this page. A fourth one refereed this page with its own programs. It found no error in the proofs, and its corrections to the text are included. It also wrote the remarks on two other papers at the end of Section 6 of PROOF.md. A fifth one compared the quotations with the two papers and checked the first remark, not the second. There has been no peer review.

```sh
sh check.sh        # about ten seconds, needs Python 3.9
```

[check.py](check.py) proves the signs for the example with exact fractions. The other parts compute zeros with many digits and test the statements and the tables ([check.out](check.out)). Planted errors must be caught. [picture.py](picture.py) draws the picture.

## Use of AI

The proofs, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Hsu and Yang, and Hsu, Lin and Yang, for the conjecture.
