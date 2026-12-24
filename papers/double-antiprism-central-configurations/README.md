# Three rings of equal masses in space: exactly one shape keeps its shape

## In short

Put n equal masses evenly on a ring. Stack three such rings above each other, with equal gaps. The top and the bottom ring are equal. The middle ring may be larger or smaller, and it is turned by half a step, so that its masses look into the gaps of the other two. Now let everything go from rest. Gravity pulls the masses together. **Which shape keeps its shape while it shrinks?**

This happens only if every mass is pulled straight to the centre, with a force in proportion to its distance from the centre. Such an arrangement is called a **central configuration**. Here two numbers can be chosen: the radius of the middle ring and the height of the outer rings.

**For every n ≥ 2 exactly one choice works.** Montserrat Corbera and Jaume Llibre conjectured this in 2013 and checked it numerically up to n = 100,000. We prove it by hand, for all n at once. That there is at least one was known before, from a theorem of James Montaldi (2015).

![Left: 15 masses in perspective, in three rings of five. The ring in the middle is larger and turned by 36 degrees. Right: the radius of the middle ring falls from about 1.41 to 1.10 and the height from 1 to 0.58 when n grows from 2 to 1000](figure/antiprism.svg)

*Left: the solution for n = 5. Right: the solution for other n. The radius of the outer rings is 1. For very large n all three rings approach one circle, but very slowly.*

**Status.** The notes behind the paper were refereed once, by a separate AI session with its own programs. The text of the paper was then refereed line by line by a further AI session, which found no gap in the proof. The corrections of wording made after that have not been refereed. Nothing is checked in Lean. Not peer reviewed. No human expert has read it.

## Check it on a pocket calculator

Take n = 2. A "ring" is then a pair of opposite masses. Put the outer pairs at (0, ±1, 1) and (0, ±1, −1) and the middle pair at (±a, 0, 0). All masses are 1. A mass at distance r pulls with 1/r². So each coordinate of the pull is the difference of the coordinates divided by r³. The arrangement is central if the following three numbers are equal. Each one is a pull towards the centre divided by the distance from the centre in the same direction. Let D = a² + 2 be the squared distance between a middle and an outer mass.

| Mass and direction | Pull / distance | a = √2, D = 4 | a = 1.2, D = 3.44 |
|---|---|---:|---:|
| middle, horizontally | $`4/D^{3/2}+1/(4a^3)`$ | 0.58839 | 0.77161 |
| outer, horizontally | $`2/D^{3/2}+1/4+2/8^{3/2}`$ | 0.58839 | 0.65186 |
| outer, vertically | $`2/D^{3/2}+1/4+2/8^{3/2}`$ | 0.58839 | 0.65186 |
| | | **works** | does not work |

For a = √2 the six masses are the corners of a regular octahedron. For n = 4 the solution is the cuboctahedron, with middle radius √2 and height 1. Corbera and Llibre noted both. For the other n the shape has no such simple name, for example:

| n | radius of the middle ring | height |
|---:|---:|---:|
| 3 | 1.4222856 | 0.9891293 |
| 5 | 1.3890377 | 0.9901010 |
| 6 | 1.3633050 | 0.9715300 |
| 10 | 1.2961642 | 0.9011608 |
| 100 | 1.1555774 | 0.6886593 |
| 100,000 | 1.0630920 | 0.4671377 |

## What is proved

Let α be the radius of the middle ring and β the height. The radius of the outer rings is 1.

| Statement | For which n | Computer used? |
|---|---|---|
| Exactly one pair (α, β) gives a central configuration (Conjecture 3 of Corbera and Llibre) | n ≥ 2 | no |
| For every α exactly one β solves the equation G(α, β) = Λ (Conjecture 1) | n ≥ 2 | no |
| The solution has 1 < α < 1 + β² and β < 6/5 | n ≥ 3 | no |
| It tends to α = 1, β = 0 | n → ∞ | no |

## Why it is true

The balance of the forces gives two equations, F(α, β) = Λ and G(α, β) = Λ, where Λ depends only on n.

1. **The second equation is a curve.** G decreases when β grows. So G = Λ has exactly one solution β = h(α) for each α. What remains is one function of one variable, E = F − G along this curve.
2. **Sums become integrals.** F and G are sums over the n masses of a ring. If n grows without bound, they become integrals over a circle. Because the middle ring is turned by half a step, the sums over distances between the middle ring and an outer ring are never larger than the integral. The other sums are never smaller. These inequalities point in the direction that the proof needs. One sum would have the wrong sign in one place, and there it cancels exactly. So one estimate serves for all n.
3. **Only one zero.** E is negative for α ≤ 1 and positive for α ≥ 1 + β². At each zero between them its slope is positive. A smooth function that crosses zero only upwards crosses it only once. To see the sign of the slope one uses two different coordinate systems, one for small and one for large α.

## What is not true, as far as we can see

**This section is numerical. Nothing in it is proved.** The theorem is about equal masses and gravity. If the masses in the middle ring are lighter, there can be three solutions. This happens for middle mass 0.1 and n = 5:

| radius of the middle ring | height |
|---:|---:|
| 0.4293 | 0.6705 |
| 0.7677 | 0.6893 |
| 1.5300 | 0.6890 |

It also happens for middle mass 0.5 and n = 13, 14, 15, while for n = 12 and n = 16 we found only one. If the force falls off like $`1/r^7`$ or $`1/r^9`$ instead of $`1/r^2`$, there are three solutions for n = 4.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 8 pages. **Start here** |
| [check/steps.py](check/steps.py) | Tests of the formulas and estimates of the proof on dense grids. Wrong versions must fail |
| [check/forces.py](check/forces.py) | A search for all solutions straight from the forces on 3n bodies, without any formula of the proof. Also the numbers for other masses and forces |
| [check/table.py](check/table.py) | The solution for n up to 100,000, compared with the printed values of Corbera and Llibre |
| [check/example.py](check/example.py) | The example above |
| [check/logs/](check/logs/) | Stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # about 30 seconds on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

You need Python 3.9 or later with NumPy. The variable `PYTHON` selects the Python program. All programs are tests in floating point. The proof does not depend on them. The logs contain rounded numbers, but another version of NumPy may still change a last digit.

## Credit and prior work

- **The question, the equations, the conjectures and the numbers:** M. Corbera and J. Llibre, "Double-antiprism central configurations of the 3n-body problem", Qual. Theory Dyn. Syst. 12 (2013), 11–24, [doi:10.1007/s12346-012-0076-y](https://doi.org/10.1007/s12346-012-0076-y). We read the [preprint](https://ddd.uab.cat/pub/artpub/2013/gsduab_3402/CorLli2013a_Preprint.pdf). They prove Conjecture 1 for even n.
- **Existence for all n:** J. Montaldi, "Existence of symmetric central configurations", Celestial Mech. Dynam. Astronom. 122 (2015), 405–418, [arXiv:1408.5854](https://arxiv.org/abs/1408.5854), Example 6. Our proof gives existence again, but it is not a new fact.
- **Not read:** F. Cedó and J. Llibre, "Symmetric central configurations of the spatial n-body problem", J. Geom. Phys. 6 (1989), 367–394, [doi:10.1016/0393-0440(89)90010-7](https://doi.org/10.1016/0393-0440(89)90010-7). It was not available. By the report of Corbera and Llibre it contains the octahedron and the cuboctahedron.

**What the searches found.** On 23 December 2026 we searched the web, arXiv, DataCite, Zenodo and, with one query, zbMATH. A proof of uniqueness was not found in the literature searched. GitHub issues and pull requests were searched by topic on the same day: nothing was found. Crossref was not available, and we had no list of the papers that cite Corbera and Llibre. So later work may have been missed. If you know of any, please open an issue.

## What is still open

- For which masses of the middle ring, and for which force laws, is the solution unique?
- Conjecture 2 of Corbera and Llibre: the equation F = Λ is solved by a curve β = H(α) that is defined for all α > 0, tends to 0 for α → 0 and grows without bound for α → ∞. The proof does not need it.

## Use of AI

The proofs, the programs, the refereeing, the audit of earlier work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Corbera and Llibre for the conjecture and Montaldi for existence.

## Licence

Code, figure and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
