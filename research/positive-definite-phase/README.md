# Can the phase of a positive definite sequence always be removed by a rotation?

**In short.** Take a probability measure on the unit circle, and let φ(n) be the mean of zⁿ. J. Rosiński and C. Ryll-Nardzewski (1985) asked: is there always one fixed number z₀ on the circle such that z₀ⁿ φ(n) is near 1 whenever |φ(n)| is near 1? **No.** The product of cosines

f(n) = cos(πn/2!) · cos(πn/3!) · cos(πn/4!) · …

is an example. It is the sequence of such a measure, and it takes values near 1 and values near −1. For every choice of z₀ there are n for which |f(n)| is as near to 1 as we like, but z₀ⁿ f(n) is near −1.

- **A small change turns the answer around.** The example comes from tossing a coin with the values 0 and 1 for each k. With three equally likely values 0, 1, 2 the answer is yes, with z₀ = exp(−2πie), e = 2.718….
- **When does z₀ exist?** For coins with any probabilities we have a complete answer: exactly if the measure has an atom, that is, a point with positive probability.
- **Other groups.** The authors asked the question for every abelian group. For finite groups the answer is yes, and for every infinite one it is no.

![Left: a coin with the values 0 and 1 gives two points on the circle, and the mean points between them. Middle: three values, and the mean points to the middle one. Right: the means of 10 and of 50 coins are multiplied. The path makes half a turn and ends near −1.](picture.svg)

> **Status (24 December 2026):** settled, the answer is no. The proofs are by hand ([PROOF.md](PROOF.md)). For the integers the answer and the example above are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof; the directing session compared the statement in Lean with the question. One AI session found a counterexample with a short proof (measures on Kronecker sets), and the directing session read that proof and found it correct. Another AI session found the example above, the results on coins and on other groups, and wrote this page. A further AI session (also a Claude model) refereed all proofs and this page on 24 December 2026. It proved every step again and found no wrong step. Its corrections are included. Its own program found, for each of 18 choices of z₀, an n with z₀ⁿ f(n) near −1. No human expert has checked anything here. We found no earlier answer in the places searched, see [prior work](#prior-work).

## An example with numbers

At n = k! the values of f are

| n | 2! | 3! | 4! | 5! | 6! | 7! | 8! | 9! | 10! |
|---|---|---|---|---|---|---|---|---|---|
| f(n) | −0.482 | +0.698 | −0.804 | +0.864 | −0.900 | +0.923 | −0.939 | +0.951 | −0.959 |

So |f(k!)| tends to 1, and the signs alternate. The choice z₀ = 1 does not work. Can another z₀ remove the signs?

**A first repair.** Take z₀ = exp(πie). Then z₀ⁿ f(n) is the mean of exp(2πinX), where X = ε₂/2! + ε₃/3! + ε₄/4! + …, and each ε_k is 0 or 1 by a fair coin. Call this mean φ(n). At n = k! everything is good now: φ(k!) → 1.

**Why it fails.** Suppose that the number n/k! is an integer plus 1/10. Then coin k gives the factor 1 with probability 1/2, and exp(2πi/10) with probability 1/2. The mean of these two points has the modulus cos(π/10) = 0.951, and its direction is exactly half-way, at 1/20 of a turn. Now take ten such coins at the same time. The ten directions add up to 10/20, which is half a turn. So the product is −0.951¹⁰ = −0.605.

With 50 coins and 1/50 instead of 1/10 we get −0.906, and with N coins and 1/N we get −cos(π/N)ᴺ, which tends to −1. There are integers n that do this up to a small error. For example, n = Σ c_k (k − 1)!, where k runs over N consecutive large numbers and c_k is k/N, rounded.

**Every repair fails.** Every number on the circle has the form z₀ = exp(−2πi(b₂/2! + b₃/3! + b₄/4! + …)) with integers b_k. So a z₀ for φ can be seen as a guess for each coin: b₂, b₃, b₄, …. The guess b_k has to stand for the mean of coin k, which is 1/2. But an integer is always at least 1/2 away from 1/2. So for infinitely many k the errors have the same sign. If we use many of these coins with small weights, the errors add up to half a turn, and |φ(n)| is still near 1.

**Why three values are different.** The mean of 0, 1, 2 is 1, and this is an integer. Now the right guess is b_k = 1 for all k. The factor of digit k is (1 + 2cos(2πn/k!))/3 after the rotation. It is real and never below −1/3. So if |φ(n)| > 1/3, then all factors are positive, and z₀ⁿ φ(n) = |φ(n)|.

## What was asked

**Jan Rosiński and Czesław Ryll-Nardzewski**, *Cylindrical measures on topological groups*, Probability and Mathematical Statistics 6 (1985), 167–172, [free PDF](https://www.math.uni.wroc.pl/~pms/files/6.2/Article/6.2.8.pdf). On pages 171 and 172:

> "Let G be an Abelian group (now without any topology) and let φ: G ↦ C be a p.d.n. function. Does there exist a homomorphism χ: G ↦ T such that φχ is continuous in the τ_{|φ|²} topology?
> Note that the positive answer to this question leads to an extension of Theorem 3.
> The authors of this note do not know the answer even when G = Z. In this case φ(n) = ∫_T zⁿ μ(dz), n ∈ Z, and the question is: does there exist a complex number z₀ ∈ T such that the implication "if |φ(n)| → 1, then z₀ⁿ φ(n) → 1" is true? The answer is "yes" if μ has either nontrivial atomic or absolutely continuous part."

Here "p.d.n." means positive definite with φ(0) = 1, T is the unit circle, and the topology τ of |φ|² is the weakest group topology in which |φ|² is continuous. Their Theorem 3 says: if φ is such a function on a locally compact abelian group, and |φ| is continuous, then there is a homomorphism χ to T, perhaps not continuous, such that φχ is continuous.

## The answer

We say that z₀ *works* if |φ(n)| → 1 implies z₀ⁿ φ(n) → 1.

**Fair coins.** Let φ(n) = f(n) = ∏_{k≥2} cos(πn/k!). No z₀ works. Moreover, for every z₀ there are n_i with |φ(n_i)| → 1 and z₀^{n_i} φ(n_i) → −1.

**Equally likely digits.** Let X = Σ_{k≥2} ε_k/k! with independent ε_k, uniform on 0, 1, …, h − 1, and φ(n) = E exp(2πinX). If h is even, no z₀ works. If h is odd, some z₀ works. In both cases the measure has no atoms and no absolutely continuous part, and φ(k!) → 1. So these cases are not covered by the remark in the source.

**Biased coins.** Let ε_k be 1 with probability p_k and 0 otherwise. Some z₀ works exactly if Σ min(p_k, 1 − p_k) is finite, and exactly if the measure has an atom.

**All measures.** Three descriptions of the measures μ for which some z₀ works:

- One can add an atom at some point a without changing which sequences n_i have |φ(n_i)| → 1. Then z₀ = 1/a. So 1/z₀ is a point where an atom would do no harm.
- Take all functions t·zⁿ with constants t of modulus 1, and all their limits in measure. This is a topological group. It must be the direct product of the constants and a closed subgroup, also as a topological space. (Without the topology this is always true.)
- There is a continuous homomorphism from this group to the circle that is the identity on the constants.

It follows that a mixture has a z₀ if one of its parts has one. This contains the two cases of the source.

**Kronecker sets.** For a measure without atoms on a Kronecker set (a compact set where the functions zⁿ come uniformly near to every continuous function with values in T), no z₀ works. This example was found before the one with cosines. It also follows quickly from a known theorem of S. Saeki and J. T. Griesmer, see [below](#prior-work).

**All abelian groups.** For the question about G: if G is finite, χ always exists. If G is infinite, there is a φ for which no χ exists.

**Theorem 3 of the source** stays true. But it does not extend from locally compact abelian groups to all abelian topological groups. A counterexample is the group of integers with the topology of |f|², which is metrizable.

## What is known and what is added

- **From the source:** the question, the topology, Theorem 3, and the remark on atoms and absolutely continuous parts. The source gives no proof of this remark. We prove it as a special case.
- **From older work:** the limits in measure of the functions zⁿ form a group that B. Host, J.-F. Méla and F. Parreau studied for its use in ergodic theory (*Non singular transformations and spectral analysis of measures*, Bull. Soc. Math. France 119 (1991), 33–90, [free PDF](https://www.numdam.org/item/BSMF_1991__119_1_33_0.pdf)). Measures with limsup |φ(n)| = 1 are called Dirichlet measures there. Our description of the measures with a z₀ is close to the lemma on pages 40 and 41 of that paper. That a measure from biased coins has an atom exactly if Σ min(p_k, 1 − p_k) is finite is a case of a classical theorem of P. Lévy on sums of independent discrete variables (named from memory, not looked up for this page). Infinite products like f, and Kronecker sets, are classical in this field. The step that a group of all measurable functions with values in T has no useful characters is standard too.
- **Not found elsewhere:** the answer to the question, the statements on digits, and the statement on all abelian groups. A reader who knows this field may see the answer quickly. The proofs use only elementary tools.
- **Not answered:** a test for z₀ that can be read off directly from any given measure.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- zbMATH: the entry and the review of the source. The review says only that questions on the continuity of positive definite functions are posed and discussed. One work is listed there as citing the source: V. Tarieladze, *Characteristic functionals of probabilistic measures in DS-groups and related topics* (2014, [free text in Russian](https://www.mathnet.ru/eng/cma17), English in J. Math. Sci. 211 (2015), 137–296). We searched its text. It extends the convolution theorem of the source to more groups (its Theorem 2.5.1). We found nothing about the question there. In its Section 2.2 V. Tarieladze says that a statement of the source on cylindrical measures (the surjectivity in Proposition 1) is not correct as it stands. We do not use it;
- zbMATH: searches for J. Rosiński, for B. Host with F. Parreau, and for rigidity sequences, Dirichlet measures and unions of Kronecker sets. Searches for centring, groups of eigenvalues and some other words gave no usable answer (error 404, or the interface was closed), so they do not count;
- the paper of Host, Méla and Parreau named above, searched for words about constants, Dirichlet measures and infinite convolutions. On pages 40 and 41 the authors say that a measure ν *sticks* to μ if ∫ zⁿ dμ → μ(T) implies ∫ zⁿ dν → ν(T). In these words the question is whether some rotated copy of μ sticks to the convolution of μ with its mirror image. We did not find this question or its answer there;
- DataCite: records by the authors of the source, by T. Byczkowski and S. Kwapień, by Host, Parreau and Méla, and searches in plain words. We judged the hits by their titles;
- one extended web search for the source and papers that cite it;
- our own list of results, and public lists of recent proofs made with AI.

**Three newer papers with near subjects** were searched on 24 December 2026 for the question and for Kronecker sets: C. Badea, S. Grivaux and É. Matheron, *Rigidity sequences, Kazhdan sets and group topologies on the integers*, [arXiv:1812.09014](https://arxiv.org/abs/1812.09014); E. Ackelsberg, *Rigidity, weak mixing, and recurrence in abelian groups*, [arXiv:2110.01802](https://arxiv.org/abs/2110.01802); J. Aaronson, M. Hosseini and M. Lemańczyk, *IP-rigidity and eigenvalue groups*, [arXiv:1203.2257](https://arxiv.org/abs/1203.2257). We did not find the question there. But the first one has, in its Section 5b.2, a theorem that is very close to our second example: for a measure without atoms on a Kronecker set, the numbers n with |φ(n) − 1| < ε are dense in the Bohr topology of the integers. It is credited there to S. Saeki, and in a stronger form to J. T. Griesmer. So for every z₀ ≠ 1 there are such n for which z₀ⁿ is not near 1. For z₀ = 1 one uses n with zⁿ near −1 on the whole set. This answers the question too.

**Not read:** the book of Host, Méla and Parreau, *Analyse harmonique des mesures* (Astérisque 135–136, 1986), which has a chapter on Dirichlet measures, and the papers of J. Aaronson and M. Nadkarni on eigenvalues of non-singular transformations. A remark that answers the question could be in one of these. MathSciNet, GitHub and Crossref were not searched.

## Checking

```sh
sh check.sh             # a few seconds, needs Python 3.9
```

[lean/](lean/) has a proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only: the product of cosines is the sequence of an explicit measure, for every z₀ there are n₁ < n₂ < … with |f(nᵢ)| → 1 and z₀ⁿ f(n) → −1 along them, and so the answer to the question for the integers is no. The proof is shorter than the one in PROOF.md; [lean/README.md](lean/README.md) explains it. The other results on this page (digits with more values, coins with any probabilities, the characterisation, other groups) are not in Lean.

[check.py](check.py) computes the fractional parts of n/k! exactly and the products in floating point. It makes the table above and tests five different z₀, each with the weights 1/10, 1/50 and 1/200 and with up to 201 coins. These n have up to about 2,600 digits. It tests the digits 0 to 2 and 0 to 4 for all n up to 20,000, biased coins, an example in another group, and two formulas of the proof with exact fractions. At the end, three false statements must be recognised as false ("planted errors" in the output, [check.out](check.out)). The program proves nothing: the proof is in PROOF.md. [picture.py](picture.py) draws the picture.

## Use of AI

The examples, the proofs, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Rosiński and Ryll-Nardzewski for the question.
