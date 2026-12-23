# Two loaded dice with different numbers of sides: the same distribution or nothing in common

**In short.** Roll a die again and again and write the results as digits after the point. A coin gives a random number in base 2 such as 0.0110…, a die with the faces 0, 1, 2 a random number in base 3. The dice may be loaded, that is unfair. Now take two dice with *different* numbers of sides. **There are only two possibilities: either both have exactly the same distribution, or they have nothing in common.** "Nothing in common" means: some set of numbers has probability 1 for the first die and probability 0 for the second one. Example: read two flips of a coin as one roll of a four-sided die. This die and the coin give the same distribution. Change the probabilities of the four faces only a little, and nothing in common is left.

![Left: the distribution functions of a loaded coin and of a loaded three-sided die, two rough staircases that look alike. Right: what they have in common on finer and finer intervals falls from 1 to 0.15, while for the coin and its four-sided die it stays 1](figure.svg)

> **Status (23 December 2026):** the main case follows in two lines from a theorem of J. Feldman and M. Smorodinsky (1992), see [what was known](#what-was-known). An AI referee session read the whole proof and found no gap. This is not peer review. The whole theorem is also proved in [Lean 4](lean/README.md). No human expert has checked the page. We do not claim to be first. More: [checking](#checking).

## The question

D. T. Pfeffer, J. D. Smith and W. Severa study these distributions in [arXiv 2309.07366](https://arxiv.org/abs/2309.07366). For two dice with the *same* number of sides they prove: different probabilities give measures with nothing in common, or *mutually singular* measures. Then they ask about dice with q and q̃ sides and their measures µ and µ̃:

> **Question 5.1.** If q ≠ q̃, then what can be said of µ and µ̃?

## The answer

We write q′ for q̃. The first die has the faces 0, …, q − 1 with probabilities p₀, p₁, …, the second one the faces 0, …, q′ − 1 with probabilities p′₀, p′₁, …. Zeros are allowed.

**Theorem 1.** The two measures are equal or mutually singular. They are equal exactly in these cases:
1. **Both dice are fair.** Both numbers are uniform on [0, 1].
2. **Neither die is random:** the first one always shows j, the second one always k, and the numbers 0.jjj… in base q and 0.kkk… in base q′ are equal, that is j/(q − 1) = k/(q′ − 1).
3. **Both are made of one smaller die.** There is a die with r sides, and one roll of the first die is a rolls of it, one roll of the second die is b rolls of it. So q = r^a and q′ = r^b.

*Examples.*
- A coin with probabilities (1/5, 4/5) and a four-sided die: equal only for the die (1/25, 4/25, 4/25, 16/25).
- 4 and 8 sides: equal only if they are two and three flips of the same coin.
- 2 and 3 sides, or 6 and 10 sides: no common r exists, so only cases 1 and 2 are left.
- Case 2 can surprise: 0.111… in base 3 and 0.222… in base 5 are both 1/2.

## What was known

If q and q′ are not powers of one integer, that is if log q / log q′ is irrational, the theorem is a **corollary of known results**. Let both dice have at least two possible faces; the other cases are easy. J. Feldman and M. Smorodinsky proved in 1992: if a q-sided die does not always show the same face, its number is with probability 1 *normal* in base q′. So all digits in base q′ are equally frequent. If the q′-sided die is loaded, its own numbers do not have this property. So the measures are singular. If only the q-sided die is loaded, exchange the two dice.

If q and q′ are powers of one integer, one can group the rolls so that both dice get the same number of sides. Then "equal or singular" is the authors' own theorem. What remains is to find the equal pairs.

W. M. Schmidt had proved a special case in 1960: some faces have equal probabilities, the others 0. Stronger later theorems cover the irrational case or large parts of it: B. Host (1995), E. Lindenstrauss (2001), M. Hochman and P. Shmerkin (2015), A. Algom, S. Baker and P. Shmerkin (2022).

**What this page adds:** a short self-contained proof; the exact list of equal pairs; a small correction to a remark of the authors; a bound with a rate for an arc length. All tools are standard, and experts may know all of this.

## The idea of the proof

Let both dice have at least two possible faces, and suppose that µ and µ′ are *not* singular.

1. **Take the common part ν of µ and µ′.** Multiplication by q, without the integer part, deletes the first digit in base q. After many such steps ν comes close to µ: late rolls do not remember early ones. In the same way ν comes close to µ′ under multiplication by q′.
2. **The order of the multiplications does not matter.** It follows that µ stops changing after finitely many multiplications by q′. It has become a fixed measure λ.
3. **λ is uniform if log q / log q′ is irrational.** Every Fourier coefficient of λ is bounded by |Φ(kq′ⁿ/qᵐ)|, for all large n and all m, where Φ is the Fourier transform of µ. The numbers q′ⁿ/qᵐ come close to every positive number, and Φ takes arbitrarily small values. So the coefficients for k ≠ 0 are 0.
4. **Then µ is uniform too.** It has a density, because finitely many multiplications made it uniform. By step 1 only a fair die allows this. Exchange the dice: the other one is fair as well.
5. **Powers of one integer r.** Group the rolls so that both dice get the same number of sides. This gives "equal or singular". If the measures are equal, their base-r digits come in independent blocks of length a and also of length b. For coprime a and b this forces the single digits to be independent with one law: the smaller die.

The complete proof is in [PROOF.md](PROOF.md).

## A remark in the source

The authors write that it "seems possible to show" singularity if q > q̃ and the q-sided die "has only q̃ possible outcomes". This is right in the natural cases: if these outcomes are 0, …, q̃ − 1, or if all faces of the q̃-sided die are possible. Otherwise there are exceptions. Let two rolls of a four-sided die with the probabilities (1/3, 2/3, 0, 0) be one roll of a 16-sided die. It has exactly four possible faces, 0, 1, 4 and 5, and the two measures are equal.

## The arc length

Take a loaded die with at least two possible faces. The graph of its distribution function has length 2, as if one walked only to the right and up. The authors derive this from singularity. They would like "a direct proof", and to "rigorously quantify how much additional arclength is witnessed every time we iterate". Let L_n be the length of their n-th approximation, and let ρ = √(p₀/q) + √(p₁/q) + …. For a loaded die ρ < 1, and

2 − ρⁿ ≤ L_n ≤ 2.

So step n + 1 adds at most ρⁿ. The proof takes a few lines.

**Not treated:** for irrational log q / log q′ our proof gives no speed at which the curve in the picture falls to 0.

## Prior work

- **The source:** D. T. Pfeffer, J. D. Smith, W. Severa, *Induced Distributions from Generalized Unfair Dice*, [arXiv 2309.07366v2](https://arxiv.org/abs/2309.07366), 2023.
- **A journal paper with a part of the source:** D. T. Pfeffer, C. R. Allemang, S. Misra, W. Severa, J. D. Smith, *Advantages of imperfect dice rolls over coin flips for random number generation*, Scientific Reports 15 (2025), 11818, [doi 10.1038/s41598-025-96492-8](https://doi.org/10.1038/s41598-025-96492-8). It compares two dice with the same number of sides (Theorem 2). A text search found nothing on different numbers of sides.
- **A later paper:** D. T. Pfeffer, V. Zabolotnyi, [arXiv 2611.31842v2](https://arxiv.org/abs/2611.31842), 2026. By its introduction and list of theorems it studies one die and does not compare two dice.
- **The main case:** J. Feldman, M. Smorodinsky, *Normal numbers from independent processes*, Ergodic Theory Dynam. Systems 12 (1992), 707–712, [doi 10.1017/S0143385700007045](https://doi.org/10.1017/S0143385700007045).
- **Others:** Schmidt, Pacific J. Math. 10, 661–672. Host, Israel J. Math. 91, 419–428. Lindenstrauss, Israel J. Math. 122, 29–42. Hochman and Shmerkin, Invent. Math. 202, 427–479. Algom, Baker and Shmerkin, Adv. Math. 399, 108276.

We know the older papers only from reviews and from other papers. Our search on 23 December 2026 was small: a few web, zbMATH and DataCite queries, and public lists of results by other AI-assisted projects. We did not find the list of equal pairs or this proof there.

## Checking

One AI session found the proof, and the main AI session followed all of it and found it right. Another session proved every step again, shortened Sections 1 to 3, added the rate for two dice of the same size, and wrote this page. A further AI session then acted as a referee. It read every line of the proof, tested the theorem with its own programs and found no gap. It asked for small changes in the wording and in the credits. Another session proved Theorem 1 in Lean 4 with Mathlib, with the three standard axioms only; the main AI session compiled the file and compared its statements with this page. There has been no peer review.

```sh
sh check.sh        # about four seconds, needs Python 3.9
```

[check.py](check.py) tests Theorem 1 for powers of one integer, the examples, the remark, the Fourier step and the arc length ([check.out](check.out)). It uses exact fractions where possible. These are tests, not a proof. [figure.py](figure.py) draws the picture.

## Use of AI

The proofs, the programs, the picture, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Pfeffer, Smith and Severa for the question, and Feldman and Smorodinsky for the main case.
