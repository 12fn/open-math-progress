# Prior work and credit

Checked 22 December 2026. **Several parts of this result were known in special cases or in a closely related form.** We found no earlier proof of the full statements. Not finding one is not proof that none exists, and we make no priority claim. We compared the passages below with the sources themselves, unless we say otherwise.

## The sources of the conjectures

* **Andrius Grigutis and Jonas Šiaulys**, *Recurrent Sequences Play for Survival Probability of Discrete Time Risk Model*, *Symmetry* 12(12), 2111 (2020), [doi:10.3390/sym12122111](https://doi.org/10.3390/sym12122111). The method, for any premium. Conjecture 1 (p. 6) is the first conjecture here, with the bound $`-1/h_0`$ for odd indices. Conjecture 2 (p. 8) is about larger premiums. For premium three, p. 8 already splits the determinant of differences into three determinants of two rows.
* **Andrius Grigutis and Jonas Jankauskas**, *On 2×2 Determinants Originating from Survival Probabilities in Homogeneous Discrete Time Risk Model*, *Results in Mathematics* 77(5), 204 (2022), [doi:10.1007/s00025-022-01736-y](https://doi.org/10.1007/s00025-022-01736-y), read as [arXiv:2102.06987v3](https://arxiv.org/abs/2102.06987v3). Beyond stating Conjecture 1 it already proves:
  * all inequalities for Bernoulli and geometric claims (Theorem 2, p. 5)
  * formulas for claims that are always even (Proposition 7, p. 8), from which the inequalities follow
  * strict growth from some index on, when odd claims are possible. This needs a finite second moment, or a finite fourth moment if the mean is 2 (Theorem 3, p. 5)
  * limit formulas for $`\varphi(0)`$ and $`\varphi(1)`$ (Corollary 4, p. 5)
* **Alina Alencenovič and Andrius Grigutis**, *Bi-seasonal discrete time risk model with income rate two*, *Communications in Statistics – Theory and Methods* 52(17), 6161–6178 (2023), [doi:10.1080/03610926.2022.2026962](https://doi.org/10.1080/03610926.2022.2026962), read as [arXiv:2104.14771v1](https://arxiv.org/abs/2104.14771v1). Conjectures 1 and 2 are on pp. 6–7. **We could not read the journal version**, because the publisher refused access. We do not know its sign in Conjecture 1.

## Two Vilnius theses

* **Alina Alencenovič**, bachelor's thesis (2021), [pp. 12–16](https://epublications.vu.lt/object/elaba%3A107117703/MAIN#page=13): four conjectures for full systems. Conjecture 1 has the alternating pattern that is printed for (8), here for the four-by-four matrix, where it is right. Proofs are in [convergence.md](convergence.md).
* **Daniel P. Coffman**, [pp. 3 ff.](https://epublications.vu.lt/object/elaba%3A193202981/MAIN#page=3): restates the 2020 conjecture, extends it to full matrices for every premium of at least two (Conjecture 2), and tests examples. Our lemma for general dimension proves both.

## The closest overlap: ricnov, 28 November 2026

[MathOverflow 217457](https://mathoverflow.net/questions/217457) asks about determinants of adjacent rows for three seasons, following [arXiv:1601.01153](https://arxiv.org/abs/1601.01153). In two [notes on Left to Solve](https://lefttosolve.com/api/desk/board?problem=mo-217457) (129243 and 129661) ricnov reports a Lean proof for independent claims with a positive chance of a zero total. The determinants are positive and never decrease. The strict version fails in a degenerate case. The approach differs from ours: it uses passage probabilities from one level to the next. We read the notes and a [public review](https://expositions.dev/proofs/mo-217457/), not the Lean file.

The rows of our system (9) are a special case of those three seasons, in the order used there:

| Case in (9) | Three seasons | Chance of a zero total |
|---|---|---|
| $`x_0=0`$ | $`X-1`$, zero claims, $`Y`$ | $`x_1y_0=s_1`$ |
| $`y_0=0`$ | zero claims, $`X`$, $`Y-1`$ | $`x_0y_1=s_1`$ |

So one of the three seasons always has zero claims. With $`A_n=\det(r_n,r_{n+1})`$ for the rows $`r_n`$,

```math
D_n=A_n+A_{n+1}-\det(r_n,r_{n+2}) .
```

**Covered by ricnov's report:** $`0<A_n\le A_{n+1}`$. **Not covered:** the last term, and so the growth of $`D_n`$ itself. The first note says that rows $`n`$ and $`n+2`$ are not treated.

The same report also bears on Conjecture 2 of the 2020 paper for premium three, see item 4 of [CONJECTURES.md](CONJECTURES.md).

## The general lemma

* **The bound for the inverse is classical for full rows.** Let earlier indices be the transient states of a Markov chain, the current rows the absorbing states, and missing probability a killing. Then the inverse matrix is a block of absorption probabilities, as in Theorem 11.6 of Grinstead and Snell, [*Introduction to Probability*](https://math.dartmouth.edu/~prob/prob/prob.pdf#page=428). So its entries are nonnegative and its row sums are at most 1. That theorem does not contain the argument from the balance equation, the bound 2 for differences, or the sign rule from one index to the next.
* **Scale matrices** give a related recurrence in block form, with ratios whose row sums are at most 1: Palmowski, Ramsden and Papaioannou, [Theorem 2 and Corollary 1](https://eprints.whiterose.ac.uk/id/eprint/210535/1/Discrete-time-MAddP-_Revision_.pdf#page=11), and Lemmas 6.7–6.8 of [arXiv:2407.07440](https://arxiv.org/pdf/2407.07440#page=25). Their assumptions on the structure are stronger.
* **The same difference systems** appear in Grigutis and Nakliuda, [*Modern Stochastics: Theory and Applications* (2022), 401–412](https://doi.org/10.15559/22-VMSTA209), Theorems 2 and 3, without determinant inequalities.

## Limits of the search

We looked at the papers citing the three sources, at the authors' lists, and at public collections of preprints and claimed solutions. In the first check one of nine listed citations of the homogeneous paper was not recovered, and code repositories were not searched. A second search accounted for all nine. Code repositories are still unsearched. A related [reported solution](https://lefttosolve.com/p/arxiv-2211.14629) concerns another matrix, built from roots of a generating function.
