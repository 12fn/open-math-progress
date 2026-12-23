# Spiroplots with three points: ellipses, other curves, or a filled ring

**In short.** Put three points in the plane. Take two of them and turn them about their midpoint by a fixed angle. Then take another pair and do the same. Repeat this round again and again, and mark every place where a point lands. Such a picture is called a **spiroplot**. Casper van Dommelen, Marc van Kreveld and Jérôme Urhausen introduced it in 2020. With three points they always saw ellipses around the centre of mass, and asked: can one prove this, or is there a counterexample?

**Both.** Add up the angles of one round, in degrees.

- **If the sum is a rational number (a fraction), the answer is yes.** All marks lie on finitely many ellipses around the centre of mass. This covers all angles that are whole numbers or finite decimals, and so all examples with three points in the two papers for which the angles are given.
- **For almost all other angles the answer is no, already for rounds of two steps with different pairs.** For example, if both steps have the angle 53.13…° (the angle whose cosine is 3/5), the marks of a point come arbitrarily close to every place in a ring. So they do not lie on any finite set of ellipses, or of other algebraic curves. This answers a further question of the authors.
- **In between there are special angles with other curves.** For two steps of 147.35…° the marks lie on circles, but none of these circles is centred at the centre of mass. For 104.47…° one gets curves with three lobes.

![Four spiroplots. (a) Two steps of 90 degrees: eight ellipses around a common centre. (b) 147.35 degrees: four circles placed around the centre. (c) 104.47 degrees: a curve with three lobes. (d) 53.13 degrees: dots that fill a ring](figure.svg)

All four pictures start with the points (0, 0), (0, 10), (10, 10), and each round has two steps, first $`v_1,v_2`$, then $`v_2,v_3`$, with the same angle. The cross is the centre of mass. The picture is made by [figure.py](figure.py).

**An example to check by hand.** Take the angle with cosine 3/5 and sine 4/5 (from the triangle with sides 3, 4, 5). A step moves a point at the place m + (x, y), where m is the midpoint of the pair, to m + ((3x − 4y)/5, (4x + 3y)/5). Start with $`v_1=(0,0)`$, $`v_2=(0,10)`$, $`v_3=(10,10)`$. The centre of mass is (10/3, 20/3), and it never moves.

- Step 1 has the midpoint (0, 5) and gives $`v_1=(4,2)`$, $`v_2=(-4,8)`$. The square of the distance of $`v_1`$ from the centre of mass is 200/9.
- Step 2 has the midpoint (3, 9) and gives $`v_2=(-2/5,\,14/5)`$, $`v_3=(32/5,\,76/5)`$.
- Step 1 of the next round gives $`v_1=(86/25,\,98/25)`$. Now the square of the distance is 68/9.

So the distance of $`v_1`$ from the centre changes, and its marks do not lie on one circle around the centre. The rest of the proof (Example 1 in [PROOF.md](PROOF.md)) uses two numbers which belong to the angle, 6/5 and 9/5. They are not whole numbers, and they lead to two different square roots, √−1 and √−19.

> **Checking status (23 December 2026):** short hand proofs, with computer tests. The notes behind this page contained the case of a rational sum and the example 3/5. They were refereed once, by a separate AI session with its own programs, and that session added the exact criterion and the circles that are not centred. These additions were proved again from the start, and tested with a new program, when this page was written. The formula for two steps and the example with three lobes were added then. After that a further AI session refereed the whole page once, with its own programs. It found no error in the proofs and corrected some sentences of this text. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer to these questions. The tools are elementary linear algebra and a classical theorem of Kronecker. The search was short. zbMATH and Crossref could not be searched. GitHub code and issues were searched by the authors' names and the topic, with nothing found. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The sources

**[B]** Casper van Dommelen, Marc van Kreveld and Jérôme Urhausen, *Spiroplots: a New Discrete-time Dynamical System to Generate Curve Patterns*, Bridges 2020 Conference Proceedings, 353–360, [PDF](https://archive.bridgesmathart.org/2020/bridges2020-353.pdf). The definition is on p. 355. On p. 359:

> (ii) Spiroplots with 3 points only give ellipses, and these ellipses are centered on the center of mass. Can we prove this, or find a counterexample?

**[S]** The same authors, *The Spiroplot App (Media Exposition)*, SoCG 2020, LIPIcs 164, 71:1–71:5, [doi 10.4230/LIPIcs.SoCG.2020.71](https://doi.org/10.4230/LIPIcs.SoCG.2020.71). On p. 71:3:

> 1. By observation we noticed that spiroplots with three points only show ellipses, and each ellipse has the same center. Can we prove this, or find a counterexample?
> 2. Do all points of a spiroplot lie on a finite set of algebraic curves? Or are there positive-area regions of the plane that are covered arbitrarily densely by plotted points, if k → ∞?

**What the page says about them.** Question 1 (and (ii)): yes for a rational sum of angles, not in general. Question 2: both can happen, already with three points. What the authors saw agrees with this: all angles that they give for three points are rational numbers of degrees.

## What is proved

"Ellipse" includes circles and segments. "Centred" means: with its centre at the centre of mass. A round has r steps, and S is the sum of its r angles.

**Theorem 1 (rational sum).** Let S be a rational number of degrees, and let N be the denominator of S/360 in lowest terms. Then for every start all marks lie on finitely many centred ellipses. For each step and each of the two points that it moves there are at most N ellipses, turned copies of each other. So there are at most 2rN (not counting a point that never moves).

| angles of the round | S | N | bound 2rN | seen by the authors |
|---|---:|---:|---:|---|
| 90, 90 | 180 | 2 | 8 | eight |
| 90, −90 | 0 | 1 | 4 | four |
| 30, 30 | 60 | 6 | 24 | "we see more ellipses" |
| 90, 45 | 135 | 8 | 32 | Figure 2 of [B], no number given |
| 90, 90, 90 (the three sides of the triangle) | 270 | 4 | 24 | eight, as some ellipses coincide |

For some special starts there are fewer. So "always eight" is right for general starts.

**The two numbers behind a round.** In complex numbers a round is a linear map. On the vectors with sum 0 it has two eigenvalues $`\lambda_1,\lambda_2`$ of modulus 1, and $`\lambda_1\lambda_2=e^{iS}`$. The marks that one point makes at one fixed step are, seen from the centre of mass,

```math
z_t=A\lambda_1^t+B\lambda_2^t\qquad(t=0,1,2,\dots).
```

A *root of unity* is a number with some power equal to 1. The number $`e^{iS}`$ is one exactly if S is a rational number of degrees.

**Theorem 2 (the exact criterion).** Let A ≠ 0 and B ≠ 0. The points $`z_t`$ lie

1. on finitely many **centred** ellipses if and only if $`\lambda_1\lambda_2`$ or $`\lambda_1/\lambda_2`$ is a root of unity,
2. on finitely many ellipses **with any centres** if and only if one of $`\lambda_1\lambda_2,\ \lambda_1/\lambda_2,\ \lambda_1,\ \lambda_2`$ is a root of unity,
3. on finitely many **algebraic curves** if and only if $`\lambda_1^a\lambda_2^b=1`$ for some integers a, b that are not both 0. If there are no such integers, the points are **dense in the ring** of all z with $`\bigl||A|-|B|\bigr|\le|z|\le|A|+|B|`$.

We call a start *general* if it has a component for both eigenvalues. Then after every step at least one of the two moved points has A ≠ 0 and B ≠ 0. All other starts give circles around the centre of mass, or fixed points.

**For two steps** with different pairs and the angles α and β there is a formula: let φ be the angle between 0° and 180° with

```math
\cos\varphi=\cos\frac{\alpha-\beta}2-\frac12\sin\frac\alpha2\sin\frac\beta2 .
```

Then the eigenvalues belong to the angles (α + β)/2 + φ and (α + β)/2 − φ. So the marks of a general start lie on finitely many centred ellipses if and only if α + β or φ is a rational number of degrees.

**Theorem 3 (almost all angles).** For almost all pairs (α, β), in the sense of area, the marks of a general start are dense in a ring. The same holds for almost all α in the case α = β.

**Examples with α = β.**

| cos α | α | eigenvalues | marks of a point (for the start of the picture) |
|---|---|---|---|
| 3/5 | 53.13…° | no relation | dense in a ring, for $`v_1`$ from 2.749 to 9.274 |
| −1/4 | 104.47…° | $`e^{-2i\alpha},\ e^{4i\alpha}`$ | on one curve with three lobes, no finite number of ellipses is enough |
| −(3 + 8√2)/17 | 147.35…° | $`i,\ e^{i(2\alpha-90^\circ)}`$ | on four circles, for $`v_1`$ with radius 5.566 and centres at distance 2.960 from the centre of mass |

The decimals are numerical.

The proofs are in [PROOF.md](PROOF.md).

## How the proof works

- **A rational sum.** A step leaves the sum of the two points alone and multiplies their difference by $`e^{i\alpha}`$. So it is a unitary map with determinant $`e^{i\alpha}`$. After taking out a common turn, the two eigenvalues become μ and 1/μ, and Aw + B/w runs through an ellipse when w runs through the unit circle.
- **The other direction.** If the marks are not dense in a ring, they fill curves $`Aw^p+Bw^q`$. Comparing frequencies shows that such a curve lies on an ellipse only if pq = 0 or p = ±q.

## What is not proved

- For more than three points we only know that the marks are sums $`\sum A_k\lambda_k^t`$ of m − 1 such terms (plus the centre of mass). So they are images, under a linear map to the plane, of points on a line that winds around a torus. This is one possible answer to the authors' question whether spiroplots are projections of curves in higher dimensions. We did not study when these marks are dense.
- For which angles the number of ellipses is smaller than 2rN.
- Nothing is said about how long it takes until the ring looks full.

## What was known, and by whom

- **Van Dommelen, van Kreveld and Urhausen (2020):** spiroplots, the observations and the questions. They proved that the centre of mass and the sum of the squared distances from it do not change ([B], Lemmas 1 and 2).

## Check it yourself

```sh
sh check.sh        # about one second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) checks the numbers of the hand example and the eigenvalues for cos α = −1/4 exactly. With floating point numbers it tests the formula for two steps for 300 pairs of angles, counts the ellipses in the table, fits the circles for 147.35…°, and shows that 30,000 marks hit all 800 cells of the ring for 53.13…° ([check.out](check.out)). check.sh also draws the picture again. The programs only illustrate. The theorems rest on the proofs.

## Use of AI

The notes, the programs, the picture, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite van Dommelen, van Kreveld and Urhausen for spiroplots and for the questions.
