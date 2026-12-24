# Which dependence functions are mixtures of associative ones?

## In short

A **copula** describes how two random quantities depend on each other, without saying anything about each one alone. Some copulas obey the associative law, like addition: these are the **associative copulas**. Some well-known families (Clayton, Gumbel, Frank) are of this kind. If you mix associative copulas, you usually leave this class. **Which copulas can be reached, exactly or as limits, by mixing associative ones?**

A. Šeliga asked four open questions about this in 2026. This paper answers two of them. **Both answers are no.**

- **Question 3.** *Can every member of the EFGM family be reached?* **No.** The family is C(u, v) = uv + θ·uv(1 − u)(1 − v), with θ between −1 and 1. It cannot be reached for **θ < −3/4**. It can be reached for **θ ≥ −1/7**. **For the values in between we do not know the answer.**
- **Question 2.** *Do the associative copulas that are "extreme" (not a mixture of any two other copulas) already generate all associative ones by mixing and limits?* **No.** The example, and the main ideas about it, are due to **Zixuan He**. What we add is one step: the argument also works for all associative copulas close to the example.

The tool for the first question is a simple test for mixtures of the simplest associative copulas, the *ordinal sums of W*. It decides the matter for whole families, see [the table](#the-results).

**Status.** Draft, 9 pages. The proofs are by hand and do not use a computer. They were found by one AI session, the notes were refereed by another one, and the text of the paper by a third one. One part is also proved in Lean 4 ([lean/](lean/)): EFGM copulas with θ < −3/4 are not limits of mixtures of *Archimedean* copulas. No human expert has checked it. Details are [below](#status).

## An example that you can follow

**What a copula is.** Take two quantities, such as height and weight, and replace each value by its rank between 0 and 1. So 0.5 is the median. The copula C(u, v) is the probability that the first rank is at most u and the second is at most v. Look at C(0.5, 0.5), the chance that both are in the lower half:

| Copula | Meaning | C(0.5, 0.5) |
|---|---|---|
| M(u, v) = min(u, v) | both ranks are always equal | 0.5 |
| Π(u, v) = uv | independent | 0.25 |
| W(u, v) = max(u + v − 1, 0) | the ranks are exactly opposite | 0 |
| EFGM with θ = −1 | weak negative dependence | 0.1875 |

**What associative means.** C(C(u, v), w) = C(u, C(v, w)) for all u, v, w. For Π this is the law (uv)w = u(vw).

**What a mixture is.** Toss a coin and use M for heads and W for tails. This is the copula ½M + ½W. Both parts are associative, but the mixture is not. Let u = v = ½ and w = ¾:

- C(½, ½) = ¼, and C(¼, ¾) = ½ · ¼ + ½ · 0 = **1/8**.
- C(½, ¾) = ½ · ½ + ½ · ¼ = 3/8, and C(½, 3/8) = ½ · 3/8 + ½ · 0 = **3/16**.

**Mixing the simplest pieces.** Cut the ranks into three classes: low, middle, high. A copula then gives a table with nine cells, where all rows and columns have the same sum. Take the three patterns

```
1 . .      . 1 .      . . 1
. . 1      1 . .      . 1 .
. 1 .      . . 1      1 . .
```

In each pattern the classes are cut into consecutive groups, and the order is reversed inside each group. These are the patterns of ordinal sums of W. (The fourth one has ones on the main diagonal.) The mean of the three has 1/3 in every cell. This is the table of **independence**.

Now take the EFGM copula, with the rows scaled to have the sum 1. The middle cell is always 1/3. The cell (low, high) is 1/3 − 4θ/27. Among the four patterns, a one in the cell (low, high) comes only with a one in the middle cell. So in every mixture the middle cell is at least as large as the cell (low, high). **For θ < 0 this is violated.** For θ = −1, for example, the cell (low, high) is 13/27, and the middle cell is only 9/27. So for θ < 0 the EFGM copula is not a mixture of ordinal sums of W, and not a limit of such mixtures.

The general test is the same idea for squares of any size: *a square above the diagonal must not lose mass when it moves by its side length towards the diagonal.*

![The unit square with three black segments that carry the mass of an ordinal sum of W. A blue square above the diagonal and the red square that arises by the shift](figure/blocks.svg)

But there are many other associative copulas. With them one gets further, at least down to θ = −1/7. To show that θ < −3/4 is out of reach one needs an inequality that holds for **all** associative copulas.

## The results

Here "in the hull of a class" means: a uniform limit of finite mixtures of members of this class.

**1. Ordinal sums of W.** A copula is in the hull of the ordinal sums of W if and only if it is symmetric and passes the test with the squares. If there is a continuous density, the test says that the density does not decrease towards the diagonal along the lines u + v = constant. This gives the table:

| Family | Parameters | In the hull of the ordinal sums of W exactly for |
|---|---|---|
| EFGM | −1 ≤ θ ≤ 1 | θ ≥ 0 |
| Clayton | θ ≥ −1 | θ = −1, θ = 0, θ ≥ 1/2 |
| Gumbel | α ≥ 1 | α = 1 |
| Frank | all real a | a ≥ 0 |
| Ali–Mikhail–Haq | −1 ≤ A ≤ 1 | A ≥ 0 |

**2. All associative copulas.** Let J(h) be the integral of C(u, 1 − h) over u from 0 to 1, and let e(h) = C(1 − h, 1 − h) − 1 + 2h. Every copula in the hull of the associative copulas satisfies, for 0 < h ≤ 1/2,

J(2h) − 2J(h) + 1/2 + (1 + h)·e(h) − h²/2 ≥ 0.

For EFGM the left side is h²·(1/2 + 2θ/3 + …), where the dots stand for terms that vanish as h → 0. So it is negative for θ < −3/4 and small h. For θ = −1 and h = 1/20 it is −1543/9600000.

**3. EFGM from −1/7 on.** The copula with θ = −1/7 is a mixture of one Ali–Mikhail–Haq copula (weight 4√2/7 ≈ 0.81) and a copula that passes the test in 1.

**4. Question 2.** The copula of Zixuan He is associative. In suitable coordinates its mass lies on four parallel segments. No sequence of mixtures of extreme associative copulas tends to it. The picture shows why it is not extreme itself: one can add a little mass at the red points and remove it at the blue ones, and the marginals do not change. The added step is that such a loop also exists for all associative copulas close by.

![Left: four parallel segments that carry the mass of the copula. Right: enlarged, a closed loop of six points with alternating signs on the three short segments](figure/loop.svg)

**What stays open.** The exact threshold for EFGM. It is a number between −3/4 and −1/7. Computations suggest that it is well below −1/7, but this is not proved. We do not claim that −3/4 is the best bound either.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Section 1 has the questions and the answers, Section 2 the ordinal sums of W and the table, Section 3 the inequality, Section 4 EFGM from −1/7 on, Section 5 Question 2, Section 6 searches and status |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [lean/CopulaMixtures.lean](lean/CopulaMixtures.lean) | The inequality for Archimedean copulas and its consequence for EFGM, in Lean 4 with Mathlib. [lean/README.md](lean/README.md) explains the statement |
| [figure/figure.py](figure/figure.py) | Draws the pictures |

## Check it yourself

```sh
sh check/run.sh        # less than a minute, should end with ALL CHECKS PASS
FC=/path/to/project sh lean/check.sh   # Lean 4.33.1 with a built Mathlib, should end with LEAN CHECK PASSED
cd paper && tectonic -X compile paper.tex
```

The first line needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script

- splits random mixtures and the tables of several copulas into the patterns above, with exact fractions;
- tests the inequality for 700 random associative copulas and four values of h, with exact fractions;
- recomputes the numbers for EFGM, and tests the two conditions for θ = −1/7 at 861 points with exact arithmetic with √2;
- tests the table of families with 40-digit decimal numbers;
- tests the numbers and the loop for Question 2 with exact fractions;
- plants wrong statements, which have to be noticed.

If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code. **These are tests, not a proof.**

## Credit and prior work

- **The questions:** A. Šeliga, *A Schur-concave shuffle of M outside the closed convex hull of associative copulas*, Iranian Journal of Fuzzy Systems 23(6) (2026), 223–238, [doi:10.22111/ijfs.2026.55340.9816](https://doi.org/10.22111/ijfs.2026.55340.9816), Open Questions 2 and 3 on p. 237. The paper also shows that independence is in the hull of the ordinal sums of W. It reports grid computations for one Clayton and one Gumbel copula and says that they "do not establish membership". Our results agree with these computations.
- **The copula for Question 2 and the main ideas about it:** Zixuan He, *An exposed associative-hull point that splits among general copulas*, [doi:10.5281/zenodo.25025859](https://doi.org/10.5281/zenodo.25025859), registered 10 December 2026. The record page was no longer available on 24 December 2026, and we know only the abstract. According to that abstract, the copula is exposed in the closed convex hull of the associative copulas and is not extreme among all copulas. The rigidity argument (reflection identity, overlap), the use of barycentres and the alternating six-step circulation are described there. We give complete proofs because we could not consult the text. What we add is that the circulation survives for every associative copula close to this one. This answers Open Question 2.
- **Open Question 1** (can a nontrivial mixture of two different associative copulas be associative?) was answered by Yuxu Chen, *Convex combinations of strict triangular norms*, [arXiv:2611.26190](https://arxiv.org/abs/2611.26190): no.
- **Other conditions for the hull of the associative copulas:** W. Trutschnig and M. Úbeda-Flores, [arXiv:2610.33646](https://arxiv.org/abs/2610.33646).
- **The table version of the test** (Lemma 3 in the paper) is close to known combinatorics, namely layered permutations and flows on a complete graph. We make no claim for it.
- **Associative copulas are limits of Archimedean ones:** E. P. Klement, R. Mesiar and E. Pap, Illinois J. Math. 45 (2001), 1393–1400.

**What the searches found.** On 24 December 2026 we searched DataCite, the web, and local copies of public lists of recent proofs made with AI. We found no other answer to Questions 2 and 3 in these places. This does not mean that there is none. GitHub, Crossref and Google Scholar were not searched. If you know of earlier work, please open an issue.

## Status

- **The proofs were found by one AI session,** except for the ideas credited above.
- **The notes were refereed by another AI session** (also a Claude model) on 24 December 2026. It found them correct after small fixes, which are included. It also improved the bound for EFGM from −1/8 to −1/7 and extended the table to whole families.
- **When the paper was written,** every step was proved again by the session that wrote it.
- **The text of the paper was refereed by a third AI session** (also a Claude model) on 24 December 2026. It proved every step again and found no gap. It asked for corrections of the wording, which are included. Its own programs tested the inequality on 4000 random associative copulas and the loop for 500 random small changes of the three short segments. It did not referee the Lean proofs.
- **In Lean:** the inequality for all Archimedean copulas and 0 < h < 1/2, and that for each θ < −3/4 there is an ε > 0 such that every finite mixture of Archimedean copulas differs from the EFGM copula by at least ε at some point. There is no `sorry`, and only the three standard axioms are used. **Not in Lean:** the known fact that Archimedean copulas are dense in the associative ones, which is needed to pass to all associative copulas; and everything else in the paper.
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite A. Šeliga for the questions and Zixuan He for the copula in Question 2.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/associative-copula-mixtures).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
