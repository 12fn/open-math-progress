# The risk of an estimator after a preliminary test: is there always just one peak?

**In short.** Test first whether an effect is zero. If the test does not reject, estimate the effect by zero, and otherwise by the observation. This is called a pre-test estimator. How large is the average squared error, as a function of the true size λ of the effect? J. H. Venter and S. J. Steel (1992) wrote the interesting part of this risk as a function h(λ). They found in many computations that it has only one peak, and conjectured that this is always so. **Yes, it is.**

- **The function rises once and then falls.** This holds for every dimension l ≥ 1, every threshold α > 0 and every number ν of degrees of freedom of the variance estimate, also ν = 1, and also when the variance is known.
- **So the worst case is unique.** There is exactly one size λ\* of the effect at which the risk is largest. The smallest value is at λ = 0. The paper uses both facts for its formulas for the largest and the smallest risk.
- **The proof is short.** Up to a constant, the risk is a Poisson average of numbers c(0), c(1), c(2), …, and these numbers rise and then fall.

![Left: the numbers c(k) for l = 2, a = 2 and known variance rise up to k = 2 and then fall. Right: the curve h for known variance, for 5 degrees of freedom and for 1 degree of freedom. Each curve starts below zero, has one peak and falls to zero.](picture.svg)

(In the picture and in the programs, a stands for the threshold α.)

> **Status (24 December 2026):** the conjecture is proved for all parameters ([PROOF.md](PROOF.md)). The whole theorem is also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof; the directing session compared the definition of h in Lean with formula (3.8) of the paper. An AI session found a proof for ν ≥ 2 and for known variance. Another AI session found the shorter proof given here, which covers every ν > 0, and wrote this page. A further AI session (also a Claude model) refereed the proof and this page on 24 December 2026. It proved every step again and found no wrong step. Its corrections to this page are included. Its own program, which integrates the definition directly, found one peak in all 200 cases tried. No human expert has checked the proof. We found no earlier proof in the places searched, see [prior work](#prior-work).

## The setting in plain words

We observe a normal vector with l components. Its mean is an unknown effect of length λ, and each component has variance 1 (this is a choice of units). An independent estimate V of the variance has ν degrees of freedom. The usual F test compares the average square of the observation with V.

- If the average square is at most αV, the effect is not significant. We estimate it by zero. The squared error is then λ².
- If not, we estimate the effect by the observation. The squared error is then the squared length of the noise.

If we always used the observation, the risk would be l, the expected squared length of the noise. With the test the risk is l + l·h(λ). So **h(λ) < 0 means that the test helps, and h(λ) > 0 means that it does harm.**

Near λ = 0 the test helps, because zero is a good guess. For large λ the test almost always rejects, and h is nearly 0. In between the test does harm, since it often sets a real effect to zero. The question is whether this harm has a single peak, or whether it can go up and down several times.

## An example by hand

Take l = 2, α = 2 and a known variance (V = 1). Let q = e⁻² = 0.1353. The chance that a chi-square variable with 4, 6, 8, 10 degrees of freedom is at most 4 is

a₀ = 1 − 3q = 0.594, a₁ = 1 − 5q = 0.323, a₂ = 1 − 19q/3 = 0.143, a₃ = 1 − 7q = 0.053.

The proof uses the numbers c(k) = 4k·a_{k−1} − (2 + 2k)·a_k:

- c(0) = −2 · 0.594 = −1.19
- c(1) = 4 · 0.594 − 4 · 0.323 = 1.08
- c(2) = 8 · 0.323 − 6 · 0.143 = 1.73
- c(3) = 12 · 0.143 − 8 · 0.053 = 1.29

and then 0.68, 0.28, … They rise up to k = 2 and then fall.

Now let N have the Poisson law with mean λ²/2. Then 2h(λ) is the average of c(N). For λ = 0 we have N = 0, so h(0) = −0.594. When λ grows, N moves to the right. The average first climbs and then goes down, as the numbers do. Its peak is h = 0.478 at λ = 2.247.

A Poisson average can never make several peaks out of one. So the only thing to prove is that the numbers c(k) rise and then fall, for all l, α and ν.

## What was asked

**J. H. Venter and S. J. Steel**, *Some contributions to selection and estimation in the normal linear model*, Annals of the Institute of Statistical Mathematics 44 (1992), 281–297, [doi:10.1007/BF00058641](https://doi.org/10.1007/BF00058641), [free PDF](https://www.ism.ac.jp/editsec/aism/pdf/044_2_0281.pdf). Formula (3.8) on page 286 defines h(λ, α; l, ν). On page 287 the authors say that they can prove the case of one dimension and known variance, and continue:

> "We studied h(λ, α; l, ν) numerically for many other choices of l and ν and always found it unimodal in λ for λ ≥ 0 and we conjecture that this is generally true. Proceeding on this conjecture, (3.12) gives the minimum value of h(λ, α; l, ν) over λ generally, and there is a unique λ\* = λ\*(α; l, ν) with 0 < λ\* < ∞ for 0 < α < ∞ […] and this maximal value is strictly greater than 0."

The paper does not define "unimodal". We use the usual meaning, which also fits the quoted passage: the function rises up to one point and falls after it.

## The answer

**Theorem.** For every l ≥ 1, 0 < α < ∞ and 0 < ν ≤ ∞ there is a λ\* > 0 such that h rises strictly on [0, λ\*] and falls strictly on [λ\*, ∞). Further h(0) < 0, h tends to 0, and h(λ) > 0 for λ ≥ λ\*.

So the conjecture and the conclusions that the authors draw from it in this passage are true.

**The idea of the proof.** The difference c(k + 1) − c(k) has the same sign as L(k) − R(k). Here R(k) is, up to constants, k/(k + (l + ν)/2) and rises with k. L(k) is a sum of positive terms, and each term falls when k grows. So the sign changes only once.

**The law of V matters.** If V could take only two very different values, the statement could fail. For l = 1 and αV = 4 or 100, with the chances 0.98 and 0.02, h has two peaks: h(2.4) = 1.56, h(4.4) = 0.46, h(8.8) = 1.36.

## What is known and what is added

- **From the paper:** the function h, the case l = 1 with known variance, the numerical evidence, and the use of the result.
- **Classical:** the Poisson mixture for noncentral chi-square laws, and the fact that Poisson averages do not create new peaks.
- **Not found elsewhere:** the proof for all l, α and ν.
- **Other observations on the same page of the paper,** also based on computations. The largest value h(λ\*) grows with α: we did not try to prove this. The value h(0) falls when α grows: this is clear from formula (3.12) of the paper. The value h(0) falls when l grows: the paper shows this in a figure with α = 2, but it is not true for every α. For α = 1/2 and known variance, h(0) is −(1 − 1.5·e^(−1/2)) = −0.090 for l = 2 and −(1 − 2.5·e^(−1)) = −0.080 for l = 4.

**A remark on Table 3 of the paper.** We computed all 27 choices in this table again. All agree up to 0.001 except three printed numbers: for l = 2, ν = 15 we get α = 1.924 (printed 1.934), for l = 5, ν = 60 we get α = 1.839 (printed 1.834), and for l = 3, ν = 15 we get the value 0.376 (printed 0.363). These may be printing or copying errors, but we cannot know. The number 1.834 is also used in the example on page 294 of the paper. The differences are small. They change neither the model selected in that example nor anything about the conjecture.

## Prior work

**The search (24 December 2026).** We found no earlier proof in these places:

- DataCite: records by the two authors, and records on pre-test estimators or hard thresholding with the word "unimodal";
- OpenCitations: the four papers listed as citing the source, by title. We searched one of them, Venter and Snyman (1997, the same journal), with text recognition, because the file has only pictures of the pages. It does not mention the question. It quotes a different conjecture of Venter and Steel (1994), on the place of the largest risk of a related estimator. We have not read the other three (Steel, Oosthuizen and Uys 2004; Leeb and Pötscher 2009; Fenga and Politis 2017);
- zbMATH: the papers of the two authors together, by title and summary, and two searches for pre-test estimators, without a hit;
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub, Crossref and arXiv, and the older books and journal papers on preliminary test estimation. We have not read the full text of a later paper of the two authors on pre-test type estimators (1994, Journal of Statistical Computation and Simulation 51), only its summary. The case may be covered by a general theorem in the literature that we do not know.

## Checking

```sh
sh check.sh             # about three seconds, needs Python 3.9
```

[lean/](lean/) has a proof of the whole theorem in Lean 4 with Mathlib, for definition (3.8) with its random variables, without gaps (`sorry`) and with the three standard axioms only. [lean/README.md](lean/README.md) explains the statement. The linear model behind the definition, the remarks and the tables are not in Lean.

[check.py](check.py) tests the sign pattern for 346 choices of l, ν and α, with exact fractions and safe bounds for the infinite sums. It compares the Poisson formula with a direct numerical integration of the definition, and it computes seven of the 27 choices in Table 3 again. These seven agree with the paper. The three numbers that differ are not in check.py; two AI sessions computed them with separate programs. It also checks the example above and the two peaks for the other law of V. At the end, four false statements must be recognised as false. The output is in [check.out](check.out). [picture.py](picture.py) draws the picture. The proof does not use the computations.

## Use of AI

The proof, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Venter and Steel for the question.
