# A stable resting point for a small fifth body near a concave kite of four masses

**In plain English.** Four heavy bodies form a concave kite (a triangle with the fourth body inside) and turn as a rigid shape. A fifth body of negligible mass can stay at rest relative to them at certain points. Kashif and Shoaib tested such points numerically and concluded that none of them is linearly stable. For one of their three mass cases we give an explicit kite with a stable resting point just below its base, and an explicit region of kite shapes for which one exists. The stable shapes are rare: about half a percent of all admissible shapes in the correct Newtonian model, if one looks only on the axis below the base. So the authors may well have met only unstable points in the examples they tried.

**What this does not say.** We do not claim the first stable points in such a system. Muhammad, Duraihem, Chen and Zotos claimed stable points in concave configurations in 2021. Our result also treats the four heavy bodies as prescribed. At our example their own motion is unstable (numerical), so a real system would not keep this shape.

> **Checking status (22 December 2026):** hand proof plus exact interval computations, **not in Lean**. Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by an AI referee from a different model family (Anthropic's Claude) that wrote its own programs, including a separate area computation by another method. The referee confirmed every certificate and asked for changes in the wording, which are made here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** Muhammad, Duraihem, Chen and Zotos (2021) already claim stable equilibria in concave axisymmetric configurations. Not found elsewhere: the rigorous parameter regions, the example at α = 1/10, β = 503/500 in both conventions, stability for the printed equations (12)–(13), and the certified area fractions. Stable points off the axis are also reported there, so their existence is not new. For our off-axis pair we claim only the interval certificate and the comparison with the axis. We could not read the full 2021 paper. The search of citing papers is incomplete, because OpenAlex refused the queries.

## Exact statement

Source: A. R. Kashif and M. Shoaib, [*Restricted Concave Kite Five-Body Problem*](https://doi.org/10.1155/2023/9434141), Advances in Astronomy (2023), article 9434141. In their coordinates the base bodies are at (±1, −α), the top body at (0, β) and the interior body at the origin. The two base masses are equal and are taken as 1 here. Case I means that exactly two of the four masses are equal. The other two masses are then fixed by (5).

We treat two systems:

- **Newtonian:** the kite rotates about its centre of mass, with the angular speed that Newton's law requires.
- **Printed:** equations (12)–(13) with base mass 1, as used in (16) and (20). The kite then rotates about the interior body with angular speed 1.

**Theorem.** Let

```math
t=\frac{\beta-\sqrt{1+\alpha^2}}{\sqrt3-\alpha-\sqrt{1+\alpha^2}} .
```

For every 0 < α < √3/8 and 0.0001 < t < 0.011, both systems have a linearly stable equilibrium of the fifth body on the axis x = 0 below the base, that is with y < −α. All masses are positive and exactly one pair is equal.

**Example.** α = 1/10, β = 503/500, with top mass about 0.25128 and interior mass about 130.72529.

| System | Stable equilibrium at x = 0, with y between | Squared angular speed |
|---|---|---:|
| Newtonian | −1.006078 and −1.006076 | about 129.114 |
| Printed, base mass 1 | −5.102711 and −5.102710 | 1 |

*Linearly stable* means that the linearised planar motion has four simple imaginary eigenvalues.

**How large the region is.** The percentages below are shares of the area, in the (α, β) plane, of all shapes with positive masses. This needs α < √3. They count only shapes with a stable point **on the axis below the base**, so for stability anywhere in the plane they are lower bounds.

| System | Certified share |
|---|---:|
| Newtonian | 0.502 to 0.515 percent |
| Printed, base mass 1 | 1.729 to 1.808 percent |

A floating-point search over the whole plane suggests about 1.8 and 5.0 percent. These two numbers have no error bound, and the referee did not check them.

**Off the axis.** At α = 1.3, β = 1.62 the Newtonian system has a certified pair of stable points near (±1.63174, 0.13707), and no stable point on the axis below the base. In terms of the angles at the base line, this shape has about 71.10 degrees (to the top body) and 52.43 degrees (to the interior body).

## What the paper says, and what changes

> It is numerically confirmed that none of the equilibrium points are linearly stable. (abstract, p. 1)

> We have taken many values of α and tested the equilibrium points for stability; however, none of the equilibrium points are stable. (p. 15, on Case I)

> The linear stability analysis revealed that none of the equilibrium points are stable. (conclusion, p. 17)

- **Read as a report on the values tried, these sentences stand.** They are compatible with our result. We do not know the full list of values that the authors tried, and we do not claim that they tried ours. At α = 0.1 their Table 2 uses β = 1.09, and we confirm that the axial point listed there is unstable. We confirm the same for the axial point of the first row, α = 1.67735, β = 1.9, although the printed inputs do not reproduce every digit of that row.
- **Read as a statement about all equilibrium points of Case I, the first and third sentences are false.** So is the second if it is read as covering every β at α = 0.1.
- **The stable points are easy to miss.** Fig. 20(a), for α = 0.1, shows only about |x|, |y| ≤ 2. In the printed system, the stable points that a numerical search found at α = 0.1 have β between about 1.005 and 1.024, and all lie outside that window.
- **One argument in the paper does not hold.** The text below (20), p. 10, excludes equilibria below the base by the sign of an expression. That expression tends to −∞ as y → −∞, and Table 2 itself lists points there.
- **The convention matters.** With base mass 1, the four bodies moving as printed do not follow Newton's law: the angular speed is wrong, and the centre of rotation is the interior body instead of the centre of mass. Equation (13) allows a general base mass m, however. With m chosen so that the angular speed 1 is right, only the centre of rotation is off. In that reading the example is stable as well, near y = −1.00621, the whole region of the theorem is stable, and the certified share is 0.506 to 0.522 percent.

The paper's mass formulas (5) and stability test (39) are correct, and we use them. Its Cases II and III are not treated here.

## What was already known

- **Shah Muhammad, Faisal Zaid Duraihem, Wei Chen and Euaggelos E. Zotos** (2021, [doi:10.1115/1.4051476](https://doi.org/10.1115/1.4051476)) claim stable equilibria for convex and concave axisymmetric configurations, with small regions shown on parameter maps. A public excerpt reports small regions where the off-axis points L₄ and L₅ are stable. We could not read the full paper, only the abstract and public excerpts, so we do not know its exact normalization or whether a proof is given.
- **Ollöngren** (1988, [doi:10.1016/S0747-7171(88)80027-0](https://doi.org/10.1016/S0747-7171%2888%2980027-0)) found three stable points for three equal masses at the corners of an equilateral triangle with a heavy central mass, as reported by Zotos and Suraj ([arXiv:1801.01378](https://arxiv.org/abs/1801.01378), pp. 2–4). **Xie, Liu and Zhou** ([arXiv:2310.00286](https://arxiv.org/abs/2310.00286), Theorem 1.5) prove linear stability for a regular ring with a sufficiently heavy centre. The equilateral shape is a singular point of (5) and is not one of the shapes in our theorem.
- **Abdelrahman Alnaqeeb** ([3 December 2026](https://doi.org/10.5281/zenodo.24788414)) claims a computer-assisted proof that no concave four-body central configuration gives a spectrally stable rigid rotation, for any positive masses. If it is right, the four heavy bodies here are unstable for every concave kite. We have read only its description.
- Other papers on related five-body kites report instability at the angles they sampled, for example Gao, Yuan and Sun ([doi:10.1007/s10509-017-3046-7](https://doi.org/10.1007/s10509-017-3046-7)).

**New as far as we found:** the items listed in the audit note above. We claim no priority for the existence of stable points in this family of problems.

## Why it is true

When β is close to its lower limit √(1+α²), the interior mass becomes very large. In the Newtonian model the equilibrium below the base then sits near the circle through the base bodies, where a dominant central mass gives a marginally stable orbit. The other masses push it slightly to the stable side. The proof writes the position and the stability test in variables that stay bounded in this limit, and then checks signs with exact integer intervals.

## Check it yourself

```sh
sh check.sh        # certificates and areas, a few minutes
sh check.sh all    # also the numerical programs and the referee's
```

The first form needs Python 3.8 or later and a C++17 compiler with 128-bit integers. The second also needs NumPy, SciPy, SymPy, mpmath, Pillow and the DejaVu Sans font.

| Program | What it does |
|---|---|
| [point.py](point.py) | Exact intervals for the example, two unstable points of Table 2, a small extra region for the printed system, and the off-axis pair ([point.out](point.out)). Part of the proof |
| [map.cpp](map.cpp), [summary.py](summary.py) | The certified map of shapes and its area ([map.out](map.out), [summary.out](summary.out), [columns.csv](columns.csv)). Part of the proof |
| [raw.py](raw.py), [survey.cpp](survey.cpp), [plot.py](plot.py) | Floating-point comparison, search over the whole plane, and the [figure](map.png) ([raw.out](raw.out), [survey.out](survey.out)). Not part of the proof |
| [audit/r1_point.py](audit/r1_point.py), [audit/r5_iv.py](audit/r5_iv.py) (written by the referee) | The example rebuilt from Newton's law, and all point certificates repeated ([r1_point.out](audit/r1_point.out), [r5_iv.out](audit/r5_iv.out)) |
| [audit/r2_cover.cpp](audit/r2_cover.cpp), [audit/r7_mixed.cpp](audit/r7_mixed.cpp) (written by the referee) | A separate area computation, and the reading with the other base mass ([r2_cover.out](audit/r2_cover.out), [r7_mixed.out](audit/r7_mixed.out)) |
| [audit/r3_more.py](audit/r3_more.py), [audit/r6_window.py](audit/r6_window.py) (written by the referee) | Numerical: the motion integrated directly, the instability of the four heavy bodies, and the window of Fig. 20(a) ([r3_more.out](audit/r3_more.out), [r6_window.out](audit/r6_window.out)) |
| [audit/strip.py](audit/strip.py) | Checks exactly that the referee's stable boxes fill the region of the theorem, in all three readings ([strip.out](audit/strip.out)) |

The referee's separate areas are 0.5017 to 0.5154 percent (Newtonian) and 1.7425 to 1.7909 percent (printed). They overlap the ranges above.

![Certified regions below the base, and a numerical search over the plane](map.png)

In the figure, "Printed" means the printed equations with base mass 1. The upper panels are certified. The lower ones are a floating-point search.

**Referee fixes applied.** The printed system is labelled by its base mass, and the other choice is treated. The window of Fig. 20(a) and the two further quotations are added. The instability of the four heavy bodies is stated. Every percentage comes with its denominator and the restriction to the axis below the base.

## Prior-work search, 22 December 2026

A first search covered DataCite, Zenodo, arXiv, zbMATH Open, MathWorld, Left to Solve and the open web. It missed the 2021 paper by Muhammad and coauthors. A second audit found that paper and the ring theorem, and checked citation lists, author pages and public code repositories.

**Gaps.** The search of citing papers is incomplete, because OpenAlex refused the queries. The publisher blocked the full text of the 2021 paper, so we could not compare its parameter regions with ours. We make no claim of priority beyond "not found".

## What is open or not covered

- A certified map of stability over the whole plane.
- Cases II and III of the paper.
- Nonlinear stability, and motion out of the plane.
- Whether any kite has both a stable four-body motion and a stable point for the fifth body.
- A Lean proof.

## Use of AI

The proof, its programs and the numerical search were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` and this page were written by another (Anthropic's Claude), which also applied the referee's fixes. The work was directed by Finnegan Norris. Please cite Kashif and Shoaib for the problem and the mass formulas, and Muhammad, Duraihem, Chen and Zotos for the earlier claim of stable points.
