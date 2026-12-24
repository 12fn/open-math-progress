# The sharp constant in a union inequality for pairwise independent events

**In short.** Many things may happen, each with a small probability. How likely is it that at least one of them happens? If they are independent, this is easy to compute. Often we know less: only that any *two* of them are independent. Then the chance of "at least one" can be smaller, but not by much. **It is always more than 0.77101… times the value for independent events, and no larger number has this property.** The exact number is

c = 2/(3(1 − e⁻²)) = 0.77101….

In 2021 I. Caragiannis, N. Gravin, P. Lu and Z. Wang stated the inequality with 1/1.299 = 0.7698. They also gave an example that shows: no number above c works. So the example is theirs. This page closes the small gap between 0.7698 and 0.77101: their example is optimal.

![The smallest possible ratio for very many events with equal small probabilities, as a function of the expected number S of events. It has local minima at S = 1, 2, 3 and 4, where the events come in twos, threes, fours and fives. The lowest one is at S = 2 with the value c.](picture.svg)

> **Status (23 December 2026):** the inequality, its strictness and the fact that c is the largest constant are proved by hand ([PROOF.md](PROOF.md)) and in [Lean 4](lean/README.md). Another AI session refereed the page. No human expert has checked it. We found no earlier proof of the exact constant. The full version of the 2021 paper, if there is one, may contain it; we did not find one. More: [prior work](#prior-work), [checking](#checking).

## An everyday picture

Five friends want to catch an early train. It is enough that one of them wakes up in time and calls the others. Each one wakes up in time on half of the days. If the five are independent, they miss the train only if all five fail to wake up. The chance of this is 1/2 · 1/2 · 1/2 · 1/2 · 1/2 = 1/32. So all is well with probability 31/32 ≈ 0.97.

Now let a twelve-sided die decide. Ten faces show the ten possible groups of three friends, one group on each face. Two faces are empty. The friends on the face wake up, the others do not.

- Each friend is on 6 of the 12 faces. So each one wakes up with probability 1/2, as before.
- Any two friends are together on 3 of the 12 faces. So both wake up with probability 1/4 = 1/2 · 1/2. If you compare any two friends, you see two independent people.
- But 2 of the 12 faces are empty, and then nobody wakes up. All is well only with probability 10/12 ≈ 0.83.

The reason: the friends wake up in groups of three. The second and the third one are of no use. The ratio is (10/12)/(31/32) = 80/93 ≈ 0.86. With very many friends, two of them awake on an average day, and groups of three, the ratio falls towards c = 0.771. The theorem says that it cannot get worse, whatever the hidden plan is, as long as any two friends are independent.

## The statement

Let X₁, …, X_n be events with probabilities p₁, …, p_n, not all 0. Let them be pairwise independent. It is enough that P(X_i and X_j) ≤ p_ip_j for all i ≠ j.

**Theorem.**
1. P(at least one) > c · (1 − (1 − p₁)(1 − p₂)…(1 − p_n)).
2. No larger constant works for all n, not even for three-wise independent events. (This means: any three of the events are independent.)

The inequality is strict for every finite n. So c is a limit value: it is approached for large n, but never reached.

## Why the number 2 appears

Let S = p₁ + … + p_n be the expected number of events. If S = k is an integer and the p_i are small, the worst plan is this one: with probability k/(k + 1) exactly k + 1 events happen, otherwise none. So P(at least one) is about k/(k + 1), while independent events give 1 − e^(−k). The ratios are

| events come in | twos | threes | fours | fives |
|---|---|---|---|---|
| S = k | 1 | 2 | 3 | 4 |
| k/((k + 1)(1 − e^(−k))) | 0.79099 | **0.77101** | 0.78930 | 0.81493 |

The constant is the smallest of these numbers, and it is reached at k = 2. If S is small, large groups are not possible without breaking pairwise independence. If S is large, somebody is awake in nearly all cases anyway. The value for k = 1 is e/(2(e − 1)).

## The idea of the proof

1. **From below.** If z of the events happen, then z/k + κz(k − z) is at most 1, and it is 0 for z = 0. This holds for every integer k ≥ 1 and every κ in a certain interval. Its mean value depends only on the single events and on the pairs. So it gives a lower bound for P(at least one). For the smallest κ this is the classical bound of Dawson and Sankoff (1967).
2. **From above.** With Q = Σp_i², the independent value is at most 1 − e^(−S)(1 − Q).
3. **The choice.** Take k = S rounded up, and take κ = c·e^(−S) if this is larger than the smallest allowed κ. Then Q cancels or helps. An inequality in one variable S is left. It is an equality only at S = 2, and there Q > 0 makes the result strict.

The [complete proof](PROOF.md) takes about a page. All its estimates can be checked with a pocket calculator.

## The examples

**Threes (Caragiannis, Gravin, Lu and Wang, 2021).** With probability 2n/(3(n − 1)) three of the n events happen, every three with the same chance. Otherwise none happens. Then p_i = 2/(n − 1), the events are pairwise independent, and the ratio tends to c. The five friends are the case n = 5.

**Twos (A. Kontorovich, 2023).** With probability n/(2(n − 1)) two of the n events happen. Then p_i = 1/(n − 1).

| n | 3 | 5 | 10 | 11 | 12 | 20 | 50 | 1000 |
|---|---|---|---|---|---|---|---|---|
| ratio for twos | 0.8571 | 0.8195 | 0.8028 | 0.8015 | 0.8005 | 0.7964 | 0.7931 | 0.7911 |
| ratio for threes | 1 | 0.8602 | 0.8060 | 0.8023 | **0.7992** | **0.7868** | **0.7770** | **0.7713** |

**Three-wise independent events** can be nearly as bad. Let all n events happen with a small probability of about 4/n³, and otherwise three, or none. The exact numbers are in [PROOF.md](PROOF.md#2-the-examples). For four-wise independence the constant is larger, about 0.925. This is not proved on this page.

## The conjecture of 2023

In [arXiv 2302.14150v3](https://arxiv.org/abs/2302.14150), Section 2, A. Kontorovich proves the inequality with the constant 1/2 and conjectures that 1/2 is not optimal. This is right. The paper then describes, for each fixed n, the family of twos as "conjecturally, an extremal one", and says: "If our conjecture is correct, the optimal constant for the lower bound is c′ = e/(2(e−1))". This is 0.79099. (The text has P(Z = 0) at one place where we read P(Z > 0).) The paper thanks Daniel Berend, Alexander Goldenshluger and Yuval Peres for raising the question of the constants.

- **The constant e/(2(e − 1)) is too large.** The example of 2021 already excludes it. That example is not mentioned in the paper.
- **For n ≤ 11 our computations agree with the family of twos.** This is computed only, not proved: linear programmes with a numerical search over all probabilities for n ≤ 7, and with equal probabilities for n ≤ 11.
- **For n ≥ 12 the threes are better.** This is computed for all n below 20000, and it is clear for all large n, because the limits are different.

## The expected maximum

Proposition 4 of the same paper says: for pairwise independent, nonnegative and integrable variables X_i, and independent variables X̃_i with the same laws, E max X_i ≥ ½ · E max X̃_i. **Here, too, ½ can be replaced by c, and c is the largest constant.**

*Proof.* For each t > 0 the events "X_i > t" are pairwise independent. So P(max X_i > t) ≥ c · P(max X̃_i > t). Integrate over t from 0 to ∞. For variables with the values 0 and 1 this is the inequality for events, so no larger constant works. ∎

The integration step is the one of that paper.

## Prior work

- **The inequality and the example:** I. Caragiannis, N. Gravin, P. Lu, Z. Wang, *Relaxing the Independence Assumption in Sequential Posted Pricing, Prophet Inequality, and Random Bipartite Matching*, WINE 2021, pages 131–148, [doi 10.1007/978-3-030-94676-0_8](https://doi.org/10.1007/978-3-030-94676-0_8). Lemma 1 has the inequality with 1/1.299. The proof is omitted in the version that we read. The authors call 1.299 "almost tight" and give the example with threes, where the ratio of the two probabilities tends to (1 − e⁻²)/(2/3) = 1.29699…. This is 1/c. They use the lemma for the revenue of a seller who offers prices to buyers one after the other. Their argument for that (Theorem 1) uses the lemma only through its constant, so 1/1.299 can be replaced by c there as well.
- **A later paper with the same constant:** Nick Gravin, Zhiqi Wang (not the Zihe Wang of the 2021 paper), [arXiv 2409.08547](https://arxiv.org/abs/2409.08547), 2024. Lemma 4.1 still quotes 1.299.
- **The conjecture:** A. Kontorovich, *Decoupling Maximal Inequalities*, [arXiv 2302.14150v3](https://arxiv.org/abs/2302.14150). The paper says that its key contributions were published as part of M. Blanchard, D. Cohen, A. Kontorovich, *Correlated Binomial Process*, COLT 2024. The constant there is 1/2.
- **The paper of the conjecture in Lean 4:** Google DeepMind, [formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), folder `arxiv/2302.14150`. By its description it proves the constant 1/2 and the limit e/(2(e − 1)) for the family of twos, and leaves the conjecture as an open remark.
- **The bound in step 1:** D. Dawson and D. Sankoff, 1967. It is classical.

**What this page adds:** a proof of the inequality with the exact constant, strictness, and the three-wise independent example.

**The search (23 and 24 December 2026).** We found no earlier proof of the exact constant. The search was limited. It was aimed at the constant, not at the three-wise independent example.
- Read: the source of the conjecture, Section 2 and Theorem 1 of the 2021 paper, and Lemma 4.1 of the 2024 paper. The COLT paper was only searched by words; it has the constant 1/2, and no conjecture about it was found.
- Searched in full text for the constant, without finding it: arXiv 2006.00516, 2209.08563, 2407.18688, 2409.06868, 2601.04079, 2602.21828, 2604.03882, 2609.02659 and 2611.20365. Also read: S. Abdallah, D. Wajc, 2612.01408. Its Lemma 5.2 improves the other bound in Lemma 1 of the 2021 paper, S/(1 + S), to S − S²/2 for S ≤ 1. The constant does not occur there.
- Title lists on arXiv for "pairwise independent" together with union, decoupling, maximal (21 papers), and with prophet, pricing, mechanism, contention resolution (9 papers).
- A few queries in DataCite, four web searches, and public lists of results by other AI-assisted projects. Two of three queries in zbMATH got no answer. Crossref and GitHub were not searched.

**Not read, and it could matter:**
- a full or journal version of the 2021 paper. We did not find one. It may contain the exact constant;
- the papers that cite Lemma 1 of the 2021 paper, apart from those above;
- the original paper of Dawson and Sankoff, and later work on such bounds by Kwerel and by Boros and Prékopa (1989).

**Events that all have the same probability.** For this case more was known. I. Benjamini, O. Gurel-Gurevich and R. Peled ([arXiv 1201.3261](https://arxiv.org/abs/1201.3261), Proposition 25) have the largest probability that none of n pairwise independent events with equal probabilities happens. R. Peled, A. Yadin and A. Yehudayoff ([arXiv 0801.0059](https://arxiv.org/abs/0801.0059)), D. Berend, P. A. Ernst, A. Kontorovich and A. Kumar ([arXiv 2407.18688](https://arxiv.org/abs/2407.18688)) and Shiwei Chen ([doi 10.5281/zenodo.25415670](https://doi.org/10.5281/zenodo.25415670), December 2026) treat k-wise independence. A. Gupta, J. Hu, G. Kehne and R. Levin ([arXiv 2406.15876](https://arxiv.org/abs/2406.15876), Lemma A.5) have a bound for unions of t-wise independent events with different probabilities. We read the relevant parts of these papers on 24 December 2026. We found no comparison with independent events there, and not the constant c.

A. Ramachandra and K. Natarajan (arXiv 2006.00516, 2209.08563) study a different ratio, the "pairwise independent correlation gap". It compares the *largest* values under pairwise independence and under any dependence.

## Checking

One AI session found the inequality with a longer proof. A second AI session refereed it, found the 2021 paper, and gave the short proof. A third one proved every step again, simplified the choice of κ, wrote the Lean proof and this page. A fourth one refereed the result: it checked every step by hand and with its own interval arithmetic, read the statements in the Lean file and compiled it, and compared the page with the text of the papers of 2021 and 2023. There has been no peer review.

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

[check.py](check.py) tests the die, the examples, the three steps and all numbers in the proof ([check.out](check.out)). For equal probabilities and n ≤ 18 it solves the linear programme exactly on a grid of probabilities. Several planted errors must be caught. These are tests, not a proof. [picture.py](picture.py) draws the picture. The [Lean file](lean/README.md) has its own check.

## Use of AI

The proof, the Lean file, the programs, the picture, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Caragiannis, Gravin, Lu and Wang for the inequality and the example, and Kontorovich for the conjecture about the best constant.
