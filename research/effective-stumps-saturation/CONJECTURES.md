# Patterns, evidence and failed extrapolations

No conjecture is required to use the general recurrence. All section references are to [proof.md](proof.md).

## Proved

* **All label sizes and feature budgets.** The minimum cost for a given nonempty survivor request is infinite if any required orientation fails the path test, and otherwise equals the request size minus an ordinary maximum matching size. The exact-output version uses a different allowed family. Evidence is the proof in §§2–4 and the [formal path partition equivalence](Chains.lean).
* **Odd cost.** The proposed asymptotic is strengthened to $D_n=B_n$ for every $n$. Section 5 gives the exact cover and §7 shows that no other label size or survivor family can reach the same ceiling earlier.
* **Even ceiling.** $\binom{2n}{n-1}$ is sharp, with the exact threshold and rigidity proved in §§8–9. Thus the small-case pattern about the ceiling holds for every even size.
* **Simultaneous layer maxima for a fixed budget.** With balanced labels the odd and even target levels admit the sums of truncated widths in §§5–6 and 9. These are existence results separately for each $d$.
* **No lost transitions.** For odd $m=2n+1$ this happens exactly when $2d\le n+1$. For even $m=2n$ with $n\ge2$ it happens exactly when $d\le n-1$ except $(n,d)=(3,2)$. At $m=2$ it happens only for $d=1$. See §10.
* **Mixed sizes.** Section 11 proves the end-run bound and matches it throughout the specified odd range. For all $n=d\ge8$, some size-$n$ and some other size of survivor are necessary. The checker covers the formula's entire budget interval at each $8\le n\le19$.

## Disproved or insufficient

* **Counting balanced middle errors always gives the whole odd curve.** False. At $m=17,d=8$ this gives 121 while the answer is 122. Section 11 supplies infinitely many counterexamples.
* **Balanced labels always suffice.** False by certified finite computation. For $m=6$ the fixed-class maxima from [small.py](small.py) for $d=1,\ldots,9$ are as follows.

| Class sizes | Maxima |
|---|---|
| 1 and 5 | 2, 4, 6, 8, 8, 8, 8, 8, 9 |
| 2 and 4 | 4, 8, 10, 12, 12, 12, 14, 14, 14 |
| 3 and 3 | 5, 9, 11, 12, 13, 13, 13, 14, 15 |

At $d=7$ the middle row wins strictly. [small.json](small.json) contains a witness. The reproduction checks the two relevant class bounds separately.

* **One-sided chains alone settle the covering cost.** A one-sided covering argument spends one feature per path. Folding even-length prefixes into the opposite layers explains why the factor of two can always be removed.
* **A request can be tested by looking only at its own transitions.** This would omit intervening runs, whose good errors can dominate requests or be necessary for realizing them. Section 4 illustrates why exact output differs from containment.

## Remaining questions outside the success rule

The recurrence gives all values but can be expensive. A closed expression for all intermediate budgets, or a way to reduce the outer antichain search significantly, would improve usability. No extrapolation of the §11 equality past its proved range is asserted. The separate question of a single nested list working for many budgets is outside this result.

