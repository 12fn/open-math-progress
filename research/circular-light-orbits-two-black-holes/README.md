# Circular light orbits around two extreme black holes: a formula for a region that was known numerically

**First, what is known and what is added.** Two extreme black holes can rest side by side. Light can then circle around the axis through both of them. For which masses and distances are there four such circular orbits, and one of them stable? **The region was already known from numerical work:** it is drawn by Sam Dolan and Jake Shipley (2016, Fig. 3, left) and in Shipley's thesis (Fig. 6.3(a)), and its two boundary lines are in a paper of Keisuke Nakashi and Takahisa Igata (2019, Fig. 7). Nakashi and Igata also give the critical mass ratio 4√3/9 = 0.7698… and the place where it occurs. **This page adds only two things:**

1. a closed formula for the boundary curve of the region;
2. a proof of the complete count: four orbits inside the region, two outside, three on its boundary, and two at the three cusps of the boundary.

![A narrow curved triangle with three cusps in the plane of the two masses. Inside there are four orbits, outside two](figure.svg)

*M₁ and M₂ are the two masses and d is the coordinate distance of the holes (units with G = c = 1). Outside the picture there are always two orbits.*

**In short.** A black hole bends light so strongly that light can run around it in a circle. A single black hole without rotation has one sphere of such orbits. For *two* black holes at rest things are more complicated. This is possible in Einstein's theory if both holes carry the largest possible electric charge, so that their repulsion balances gravity. We look at light that runs in a circle around the line through the two holes.

There are always at least two such circles. If the masses are similar and the distance is right, there are four. In that case one of the four is *stable*: light that is slightly disturbed stays near it. This is unusual. Around ordinary single black holes, circular light orbits outside the hole are unstable.

**An example you can check by hand.** Let both masses be equal to the distance d, and choose units with d = 2. So M₁ = M₂ = 2, and the holes are at z = 1 and z = −1. Put U = 1 + 2/r₁ + 2/r₂, where r₁ and r₂ are the distances from the holes. For a circle with radius ρ in the plane half-way between the holes, r₁ = r₂ = r with r² = ρ² + 1, and the condition for a light orbit is

```math
1+\frac4r=\frac{8\rho^2}{r^3}.
```

- **ρ² = 3:** r = 2, and both sides are 3. *(This is the stable orbit.)*
- **ρ² = 5 + 2√5:** r² = 6 + 2√5, so r = 1 + √5. The left side is 1 + 4/(1 + √5) = √5. The right side is 8(5 + 2√5)/(16 + 8√5) = √5.

Two more orbits lie above and below this plane, at z = ±0.618… = ±1/φ with ρ² = √5/φ, where φ is the golden ratio. So there are four. This example is due to Dolan and Shipley.

> **Checking status (23 December 2026):** hand proof, with exact and numerical tests. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound with fixes": two gaps in the part on the cusps, and missing references to earlier numerical work. The fixes are made here. The proof of the count on this page is a shorter one that comes from that session. It was worked out in full when this page was written. A second separate AI session then read all of this page, with the proof, and tested it with its own programs. The verdict was "ready with fixes", and the fixes are made here. It also found that a recent paper with a proof for equal masses had to be named. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** the region, the critical ratio, the case of equal masses and "at least two" are known, see below. We found no formula for the boundary curve and no proof of the full count. GitHub was searched for the topic on the same day: nothing found. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## What is proved

The setting is the Majumdar–Papapetrou solution with two black holes. A *circular light orbit* is a circle around the axis through the holes, outside the holes, that a light ray can follow. The two directions count once.

**Theorem (boundary).** For 3 ≤ s ≤ 6 let $`z=\sqrt{\frac{(s-3)(6-s)}{9s-22}}`$. The boundary of the region is the curve

```math
\frac{2M_1}d=\frac{(1+z)(s-2z)^{3/2}}{2(s-2)},\qquad\frac{2M_2}d=\frac{(1-z)(s+2z)^{3/2}}{2(s-2)}
```

together with its mirror image (M₁ and M₂ exchanged). It is a simple closed curve, smooth except for exactly three cusps:

| s | 2M₁/d | 2M₂/d | |
|---|---|---|---|
| 3 | 3√3/2 = 2.598 | 2.598 | cusp, equal masses |
| 14/3 | 2 | 8/(3√3) = 1.540 | cusp, critical mass ratio (and its mirror image) |
| 6 | 3√6/4 = 1.837 | 1.837 | smooth, equal masses |

**Theorem (count).**

| (2M₁/d, 2M₂/d) | circular light orbits | stable ones |
|---|---|---|
| inside the curve | **4** | 1, on the side of the larger mass |
| on the curve, not at a cusp | **3** | 0 |
| at one of the three cusps | **2** | 0 |
| outside the curve | **2** | 0 |

**Consequence.** Four orbits occur at some coordinate distance exactly if the smaller mass is more than 4√3/9 = 0.7698… times the larger one. If the coordinate distance equals the larger mass, there are four orbits for each such mass ratio. This proves the critical value given by Nakashi and Igata. In the variable η = (M₁ − M₂)/(M₁ + M₂) of Dolan and Shipley it is (43 − 24√3)/11 = 0.1300….

"Stable" means here that the function h = ρU², which plays the part of a potential for light, has a strict local maximum. All proofs are in [PROOF.md](PROOF.md).

**How the proof works.** One can turn the question around. For each point of the plane there is at most one pair of masses for which a light orbit passes through it, and this pair is given by a simple formula. So the orbits for given masses are the points that this map sends to them. The map folds the plane along one closed curve. The number of points over a pair of masses can only change where one crosses the image of the fold. So it is enough to count at one place inside and at one place outside, and for equal masses this is easy.

## What is not proved or not treated

- Other closed light orbits, for example in planes that contain the axis, or figure-eight orbits.
- What happens near the orbits on the boundary curve. We only show that they are not local maxima of h.
- Black holes with less charge, which need a strut between them. Dolan and Shipley treat such cases numerically.
- Three or more black holes.
- The same count for a particle in the Newtonian field of two fixed centres is a different problem, and we say nothing about it here.

d is the *coordinate* distance. The proper distance between the two horizons is infinite.

## What was known, and by whom

- **Sam R. Dolan and Jake O. Shipley,** *Stable photon orbits in stationary axisymmetric electrovacuum spacetimes*, Phys. Rev. D 94 (2016), 044038 ([arXiv:1605.07193](https://arxiv.org/abs/1605.07193)): **the region as a numerical picture** (Fig. 3, left), and "Beyond η ≳ 0.13, SPOs do not exist", where SPO means stable photon orbit. For equal masses the exact range √(16/27) ≤ d/M ≤ √(32/27), quoted there from their earlier paper [arXiv:1603.04469](https://arxiv.org/abs/1603.04469). The example above is from the same place. The same picture is in **Jake Shipley's** thesis ([arXiv:1909.04691](https://arxiv.org/abs/1909.04691)), Fig. 6.3(a). The thesis also says that closed-form expressions for such regions were in general not found.
- **Keisuke Nakashi and Takahisa Igata,** *Effect of a second compact object on stable circular orbits* ([arXiv:1908.10075](https://arxiv.org/abs/1908.10075), 2019): **the critical ratio** $`\nu_\infty=4\sqrt3/9`$ in equation (25), its position (ρ, z) = (2√2/3, 1/6) at half distance ½ (larger mass 1), and both boundary lines as functions of the mass ratio (Fig. 7). For the ratio 0.9 they give the half distances 0.4679 and 0.5198. Our formula gives the same numbers. We saw no derivation of the critical ratio there.
- **Andreas Wünsch, Thomas Müller, Daniel Weiskopf and Günter Wunner,** *Circular orbits in the extreme Reissner–Nordström dihole metric* ([arXiv:1301.7560](https://arxiv.org/abs/1301.7560), 2013), p. 10: that there are at least two orbits, that their function is monotonic on the side of the smaller mass, and "Thus, up to four roots can exist. Here, the two-dimensional parameter space and the complexity of Eq. (40) make exact analysis difficult." This page carries out this analysis.
- **Pedro Cunha, Carlos Herdeiro and João Novo** ([arXiv:2401.05495](https://arxiv.org/abs/2401.05495), 2024): a general theorem on the total topological charge of light rings around several black holes on a line. For two holes it implies that the saddles are two more than the maxima if there is no minimum. We know it only from a citation.
- **Equal masses:** Ning Tang and Zhongkai Tao, *Long lived QNM for multiple black holes* ([arXiv:2611.24063](https://arxiv.org/abs/2611.24063), November 2026), **prove** for which distances there is a stable orbit, and that there is then only one (Proposition 4.1). They describe the orbits off the symmetry plane with the same parameter as our Section 5. Equal masses were treated before by several authors, also by Flávio Coelho and Carlos Herdeiro ([arXiv:0909.4413](https://arxiv.org/abs/0909.4413), 2009). S. V. Chernov ([arXiv:2401.10871](https://arxiv.org/abs/2401.10871), 2024) states that there may be two or four orbits for unequal masses.

The physics is therefore not new. What we add is a formula and a proof.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [check.py](check.py) | Proves the algebraic identities with exact fractions, checks the example and the special points, compares with the numbers of Nakashi and Igata, and counts orbits numerically for several hundred pairs of masses, straight from the metric and without the formulas of the proof ([check.out](check.out)) |
| [figure.py](figure.py) | Draws the picture from the closed formula |

## Not checked

- The papers of Cunha, Herdeiro and Novo and of Coelho and Herdeiro were not read for this page, and newer papers that cite the works above were searched only in part.
- The figures of Nakashi and Igata and of Shipley's thesis were not compared by eye, only by their captions and the numbers in the text. Fig. 3 of Dolan and Shipley was looked at by the referee.
- The quotations were compared with the text extracted from the PDFs.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Dolan and Shipley and Nakashi and Igata for the region and the critical ratio, and Wünsch, Müller, Weiskopf and Wunner for the question.
