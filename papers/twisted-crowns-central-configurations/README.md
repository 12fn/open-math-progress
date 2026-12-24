# Two rings of masses that circle a common centre: three shapes, or two if all masses are equal

## In short

Put n equal masses on a circle, evenly spaced. Put n other equal masses on a second circle with the same centre, so that each one is halfway between two of the first ring as seen from the centre. Let everything attract by Newton's law of gravity. For special sizes of the second circle the whole figure can turn around its centre like a rigid wheel: no distance ever changes. Such a figure is called a **central configuration**, and this kind is called a **twisted crown**.

**How many sizes work? For every n ≥ 5 and every ratio of the two masses exactly three. If the masses of both rings are equal, two of the three are the same shape at different size, so there are two shapes.** Esther Barrabés and Josep Maria Cors conjectured this in 2019 (Conjecture 1, four items). We prove all four items. We also show that exactly one of the figures is convex, that is, has no dents.

![Three figures of two pentagons. Left: the pentagon of heavy masses is inside, a = 0.5844. Middle: both rings have almost the same size, a = 1.0827. Right: the pentagon of heavy masses is outside, a = 2.0548](figure/crowns.svg)

*The three figures for n = 5 when one ring has twice the mass of the other. Each panel has its own scale. Only the middle one is convex.*

**What is not claimed.** The first item of the conjecture says that a certain function F has exactly two zeros. Barrabés and Cors write in 2019 that, as far as they know, nobody has proved it. But it is contained in a theorem that A. C. Fernandes, B. A. Garcia, J. Llibre and L. F. Mello published in 2018 ([J. Geom. Phys. 124, 199–207](https://doi.org/10.1016/j.geomphys.2017.11.003), Theorem 1(b)). Their proof does not write out this step and refers to an older paper that we could not get. **So we do not claim that item 1 is new.** Our proof does not use theirs. Also, the convex figure was known to exist for n ≥ 5, if item 1 holds. We add that there is only one. Details are [below](#credit-and-prior-work).

**Status.** The notes behind the paper and then its text were refereed, each once, by separate AI sessions with their own programs. No error was found in the proofs. The second one found that some earlier work was not credited. The corrections made after that have not been refereed. Nothing is checked in Lean. Not peer reviewed. No human expert has read it.

## Check it on a pocket calculator

Take n = 5, masses 1 on the circle of radius 1 and masses 2 on the circle of radius a. The figure can turn rigidly exactly if the pull towards the centre, divided by the distance from the centre, is the same for both rings. Compute

```math
u=1+a^2-1.618034\,a,\qquad v=1+a^2+0.618034\,a,\qquad t=(1+a)^2,
```

```math
P=1.376382+2\left(\frac{2(1-0.809017\,a)}{u^{3/2}}+\frac{2(1+0.309017\,a)}{v^{3/2}}+\frac1t\right),
```

```math
Q=\frac1a\left(\frac{2.752764}{a^2}+\frac{2(a-0.809017)}{u^{3/2}}+\frac{2(a+0.309017)}{v^{3/2}}+\frac1t\right).
```

P belongs to the masses 1 and Q to the masses 2. Here 0.809017 = cos 36°, 0.309017 = −cos 108°, and 1.376382 is the pull of a ring of five unit masses on one of its own members.

| a | u | v | t | P | Q | |
|---:|---:|---:|---:|---:|---:|---|
| 0.584431 | 0.39593 | 1.70276 | 2.51042 | **12.7628** | **12.7628** | works |
| 1.082655 | 0.42037 | 2.84126 | 4.33745 | **4.7736** | **4.7736** | works |
| 1.5 | 0.82295 | 4.17705 | 6.25000 | 1.2381 | 2.4389 | does not work |
| 2.054839 | 1.89756 | 6.49232 | 9.33204 | **0.9724** | **0.9724** | works |

No other value of a makes P and Q equal. That is the theorem for this case.

## What is proved

Write m for the ratio of the masses, F for the function of Barrabés and Cors, and $`z_1<1<z_2`$ for its zeros. The second ring has radius a, the first one radius 1.

| Statement | For which n | Computer used? |
|---|---|---|
| Item 1: F has exactly two positive zeros. Also for every force law $`1/r^{p+1}`$ with p > 0 | n ≥ 3 | no |
| Item 2: a radius a is possible for some m exactly in $`(0,1/z_2)\cup(z_1,1/z_1)\cup(z_2,\infty)`$ | n ≥ 4 | for n ≤ 69 |
| Items 3 and 4: for every m > 0 there is exactly one radius in each of the three intervals. So three figures for m ≠ 1 and two for m = 1 | n ≥ 4 | for n ≤ 69 |
| Exactly one of the figures is convex, and its heavier ring is the outer one | n ≥ 5 | for n ≤ 69 |

For n = 4 the count is a theorem of Barrabés and Cors. Ours is a second proof. For n = 3 the count is 1, 2 or 3, as they showed.

**Where the computer is used.** The proof needs four kinds of inequalities. They are proved by hand for large n. The rest is proved in interval arithmetic, that is, with guaranteed bounds for all rounding errors: some signs on an interval for n = 4, 5, 6, one sign for n = 5 to 9, one for n = 7 to 12, and one pair of signs for n = 7 to 69. The paper has the table in Section 7. Two programs with different arithmetic and different formulas prove this list.

## Why it is true

The mass ratio that belongs to a radius a is a quotient H(a) = N(a)/D(a). Because of a symmetry only 0 < a ≤ 1 matters. The key is a formula that writes one part of the forces as an integral in which everything grows with a. It shows that N first rises and then falls, and that D first falls and then may rise. So each has exactly one zero. The four inequalities put the turning points and zeros in the right order. Then H rises from 0 to infinity on each of the three intervals, and takes every value m once on each.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 11 pages. **Start here** |
| [check/certificate.py](check/certificate.py) | Part of the proof: the finite list, in interval arithmetic with 200 binary places |
| [check/second.py](check/second.py) | The same list with a second program: other arithmetic, other formulas, other points, and up to n = 130 |
| [check/formulas.py](check/formulas.py) | Tests of the formulas and estimates. Wrong versions must fail |
| [check/forces.py](check/forces.py) | A direct count from the forces on all 2n bodies, and the example above |
| [check/powers.py](check/powers.py) | Other force laws on a grid. Evidence only |
| [check/logs/](check/logs/) | Stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the figures |

## Check it yourself

```sh
sh check/run.sh        # about 15 seconds on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

You need Python 3.9 or later with NumPy and mpmath. The two interval programs need only the standard library. The variable `PYTHON` selects the Python program.

## Credit and prior work

- **The question, the conjecture and the reduction to F and H:** E. Barrabés and J. M. Cors, "On central configurations of the κn-body problem", J. Math. Anal. Appl. 476 (2019), 720–736, [doi:10.1016/j.jmaa.2019.04.010](https://doi.org/10.1016/j.jmaa.2019.04.010). We read the [preprint](https://ddd.uab.cat/pub/artpub/2019/204399/cenconbod_a2019v476n2p720.pdf), not the journal version. They prove that a figure exists for every mass ratio, count exactly for n = 3 and 4, derive item 2 and "at least three" from item 1, and check numerically that H increases for n ≤ 100. An earlier version is [arXiv:1612.07135](https://arxiv.org/abs/1612.07135).
- **Item 1 in earlier papers:** A. C. Fernandes, B. A. Garcia, J. Llibre and L. F. Mello, "New central configurations of the (n+1)-body problem", J. Geom. Phys. 124 (2018), 199–207, Theorem 1(b), read in the [preprint](https://ddd.uab.cat/pub/artpub/2018/gsduab_4578/FerGarLliMel2017.pdf). A body of null mass has 3n + 1 possible places, and two of them lie on each semi-axis between two masses. That is item 1. For the proof they refer to D. Bang and B. Elmabsout ([2004](https://doi.org/10.1023/B:CELE.0000043568.88562.bf)), which we could not get. Barrabés and Cors say of that paper in 2016 that the count is not proved there ([arXiv:1612.07135](https://arxiv.org/abs/1612.07135), p. 9). M. Corbera, J. Llibre and P. Yuan repeat the count in 2020 ([Regul. Chaotic Dyn. 25, 250–272](https://doi.org/10.1134/S1560354720030028), Lemma 1(c)).
- **Convex figures:** Barrabés and Cors, "On strictly convex central configurations of the 2n-body problem", J. Dynam. Differential Equations 31 (2019), 2293–2304. They prove that for n ≥ 5 a convex figure is strictly convex. In "Convex central configurations of two twisted n-gons" ([2015](https://doi.org/10.1007/978-3-319-22129-8_3), Theorems 3 and 4) they state, if item 1 holds, that for n ≥ 5 there is at least one convex figure for each mass ratio, and they settle n = 4. We add that for n ≥ 5 there is only one.
- **Four and four equal masses:** issue 87 of [OpenRSI-Foundation/physics-commons](https://github.com/OpenRSI-Foundation/physics-commons/issues/87) (3 December 2026) lists the configurations of eight equal masses with a rotational symmetry of order at least three. As it was reported to us, it has the regular octagon and two squares turned by 45° with the ratio of radii 0.5861626983. That is our case n = 4, m = 1, and our value is 0.58616269829. We have not checked that list.
- **The untwisted case:** R. Moeckel and C. Simó (1995) show that there are exactly two figures when the rings are aligned. By X. Yu and S. Zhang (2012) no other angles are possible, and by S. Zhang and Q. Zhou the masses in each ring must be equal. We quote these theorems after Barrabés and Cors and did not check them. If they are used as stated there, two rings of n ≥ 4 bodies with different masses have exactly five central configurations.
- **The method** of the integral formula is the one of [polygon-charge-equilibria](https://github.com/12fn/polygon-charge-equilibria).

**Papers that must be compared.** We could not get two papers of D. Bang and B. Elmabsout ([2003](https://doi.org/10.1088/0305-4470/36/45/006) and 2004, linked above) and A. C. Fernandes and C. Vidal, "Crown relative equilibria for the vortex problem" ([2025](https://doi.org/10.1016/j.jmaa.2025.129287)). Any of them may contain a part of this. We also did not see S. Zhang and C. Zhu, "Central configurations consist of two layer twisted regular polygons" ([2002](https://doi.org/10.1007/BF02880037)). By the report in [arXiv:1912.00834](https://arxiv.org/abs/1912.00834) it is about two polygons in different planes.

**What the searches found.** Separate AI sessions searched zbMATH Open, Crossref, DataCite, Zenodo, arXiv and the web on 23 December 2026. They found no proof of items 3 and 4 for any n ≥ 5. GitHub was searched by name and topic, code and issues, on the same day, and only the issue named above was found. These searches missed the papers of 2015, 2018 and 2020 that are named above. They were noticed later. So the searches may have missed more. If you know of earlier work, please open an issue.

## What is still open

- Items 2 to 4 for other force laws. In floating point three figures seem to be the rule for n ≥ 4 and every p > 0.
- A proof for all n without a computer.
- Three or more rings.

## Use of AI

The proofs, the programs, the refereeing, the audit of earlier work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Barrabés and Cors for the conjecture.

## Licence

Code, figures and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
