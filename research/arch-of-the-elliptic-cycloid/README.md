# The arch of the elliptic cycloid: its length is always elementary

**In short.** A wheel rolls on a road. A point on its rim draws an arch from one contact with the road to the next. For a circle of radius r this arch has length exactly 8r. Now let the wheel be an ellipse. **Is there still a formula for the length of the arch, or does it need a new kind of function, as the perimeter of the ellipse does?** In 2026 Matthew A. Pons and Nicholas D. White showed that there is one if the point starts at an end of the long axis, and asked about all other points. **There is always a formula, for every ellipse and every point on it.** The idea: the arch is exactly as long as a curve that we get from a parabola by inversion in a circle, and the length of that curve can be computed. For the ellipse with half axes 1 and 2 in the picture the length is 13.473….

![Left: an ellipse rolls on a line, and its point P draws an arch from start to end. Right: the ellipse at rest, a tangent line at C, and the foot F of the perpendicular from P to this line; the closed curve drawn by F has the same length as the arch](figure.svg)

> **Status (23 December 2026):** proved by hand, not in Lean. One AI session refereed a first proof and gave the proof of Theorem 1 below. Another one refereed this page with both proofs. No human expert has checked anything. The ingredients are classical, and the length of inverted parabolas may be in the literature of the nineteenth century. We make no claim to be first. More: [checking](#checking), [prior work](#prior-work).

## The statement

The ellipse has the half axes 0 < a ≤ b; put c = √(b² − a²). Its points are E(t) = (a sin t, −b cos t). The drawing point is P = E(s), with any real s. (So s is the usual parameter of the ellipse, not the angle at the centre. Pons and White introduce s as that angle, but their formulas use E(s).) At the start the ellipse touches the line at P. It rolls without slipping until it touches at P again. L = L(s, a, b) is the length of the path of P. The circle is the case a = b. The flat case a = 0 is excluded: a rod of length 2b tumbles over its ends, and P draws two half circles of total length 2πb.

*Elementary* means: built from constants and variables by +, −, ·, /, roots, exp and log. With complex numbers this includes sin, cos, arccos and so on.

**Theorem 1.** For all 0 < a ≤ b and all s

L = 4ab ∫_{−∞}^{∞} √q(u) / D(u) du, where

- q(u) = a²(u cos s − sin s)² + b²(u sin s + cos s)² = Au² + 2Bu + C,
- D(u) = a²(1 + u²)² + c²(2u cos s + (u² − 1) sin s)² > 0.

So the integrand has an elementary antiderivative.

**Theorem 2.** L itself is elementary in a, b, s. Let 0 < a < b and 0 < s < π. Put z = c(cos s/b + i sin s/a), and let w₊, w₋ be the square roots with positive real part of

w_±² = a² + b² + a² sin² s + b² cos² s ± (2/c)(b³ cos s − i a³ sin s).

Then, with the principal value of arccos,

**L = 2 Re [ w₊ arccos(1 − z) + w₋ arccos(1 + z) ].**

The real part is half the sum of a number and its conjugate, so the right side is elementary in a, b, s. For other s use L(s + π) = L(s) (turn the ellipse by a half turn). For a = b we have L = 8a, and for s = 0 the limit is

L = 2(b + c)√((2b − c)/c) arccos(1 − c/b) + 2(b − c)√((2b + c)/c) arcosh(1 + c/b).

Theorem 2 is proved in [PROOF.md](PROOF.md) with residues. Theorem 1 already answers the question; here is its proof.

## Proof of Theorem 1

**Step 1: the speed of P.** Let E(t) be the contact point and θ the angle of the tangent there. Put N(t) = |E′(t)|² = a² cos² t + b² sin² t = a² + c² sin² t. Then θ′ = ab/N. Let R be the rotation by −θ, and σ the length rolled so far. P is at the place (σ, 0) + R(P − E). In its derivative σ′(1, 0) and −RE′ cancel, as nothing slips. Only the change of R remains, so the speed is |P − E| θ′ and

L = ab ∫_s^{s+2π} |P − E(t)| / N(t) dt. (1)

This is Theorem 2 of Pons and White.

**Step 2: one substitution.** Let v = (t − s)/2, which runs from 0 to π, and u = cot v. Then sin² v = 1/(1 + u²), and

- sin t − sin s = 2 sin v cos(s + v) = 2 sin² v (u cos s − sin s),
- cos s − cos t = 2 sin v sin(s + v) = 2 sin² v (u sin s + cos s),
- sin t = (2u cos s + (u² − 1) sin s)/(1 + u²).

So |P − E| = 2√q/(1 + u²) and N = D/(1 + u²)². With dt = −2 du/(1 + u²), (1) becomes the integral of Theorem 1.

**Step 3: elementary.** We have AC − B² = a²b² > 0, so q is a quadratic polynomial with positive values. A rational function of u and √q has an elementary antiderivative (Euler's substitution). As u = cot((t − s)/2) is elementary, this holds for (1) as well. For a = b the integral is 4a ∫ (1 + u²)^{−3/2} du = 8a. ∎

## The reason: a parabola

Under the root in (1) one expects a polynomial of degree 4 in u, and so an elliptic integral. Why only degree 2? The short answer: P is on the ellipse, so |P − E(t)|² has a double zero at t = s, and u sends this place to infinity. The parabola gives a picture of this.

**The arch and the feet (Steiner).** Let F be the foot of the perpendicular from P to the tangent at E(t) (the point C in the picture). If h is the distance and n(θ) the unit normal, F − P = hn. Then F′ = h′n + hn′ and E − P = hn + h′n′ (derivatives in θ). So |F′| = |E − P|: *F moves as fast as P does when the ellipse rolls.* The curve of F, the pedal curve, has the length L.

**The feet and the parabola.** Invert F in the unit circle around P: X = (F − P)/|F − P|². From the equation of the tangent and Step 2,

X = (b sin t, −a cos t)/(2ab sin² v) = (b(2u cos s + (u² − 1) sin s), −a((u² − 1) cos s − 2u sin s))/(2ab).

Both coordinates are quadratic in u, and the vectors at u² and u are independent, so X runs through a parabola. (The polar reciprocal of a conic about one of its own points is a parabola.) Its speed |X′| = √q/(ab) is the root of a quadratic. Inversion divides it by |X|² = D/(4a²b²). This gives Theorem 1 again: **L is the length of an inverted parabola.** If P is not on the ellipse, X runs through another kind of conic, and this argument stops.

## Prior work

- **The source:** M. A. Pons, N. D. White, *Properties of Elliptic Cycloids*, Geometry 3 (2026), no. 1, 4, [doi 10.3390/geometry3010004](https://doi.org/10.3390/geometry3010004). It has the integral (1) and the value 8r for the circle. For s = 0 it works out a = 1, b = 2 and says that a similar technique solves all 0 < a < b. At the end of Section 4:

  > Currently, it is unclear if the integral in question is always solvable using elementary functions or if there are values of s, b and a for which the integral is not solvable using elementary functions and we leave this as an open problem to explore.

- **Classical:** Steiner's theorem on roulettes and pedal curves, polar reciprocals, Euler's substitution. Quoted from memory.
- **A focus instead of a point on the rim:** S. Spitzer, Archiv der Mathematik und Physik 48 (1868) 235–238, showed that the arch drawn by a focus has the same length for all ellipses with the same long axis. We read only the review in zbMATH (JFM 01.0183.01). This also follows from Steiner's theorem: the feet F then run through the circle of radius b around the centre, so the length is 2πb.
- **Named by the authors:** T. Yoon, *Cycloid, Semi-cycloid, Elliptic Cycloid and Elliptic Semi-cycloid* (viXra 2412.0053, 2024), is the only earlier work with some of their results that they name. It treats a point at an end of an axis and gives equations and an area, but no length of the arch of an elliptic cycloid.

On 23 December 2026 we found no closed form for this arch in a few web searches, in DataCite (one query with 64 results, of which the first 25 were looked at, and one with 4 results), in zbMATH (the query "elliptic cycloid" has one result, the paper of Spitzer) and in some public lists of results by other AI-assisted projects.

One small arXiv query (elliptic cycloid, rolling ellipse) gave nothing on this question. B. Shapiro and G. Tahar, *Plane rectifiable curves: old and new* (arXiv 2605.09626), treat curves whose length is an algebraic function; cycloids do not occur there.

**Not read, and it could matter:**
- two more works cited in the source: F. Kuczmarski, *Roads and Wheels, Roulettes and Pedals* (2011), D. G. Robinson, *An Arc Length Identity for Limaçons, Ellipses, and Cycloids* (2025);
- W. H. Besant, *Notes on Roulettes and Glissettes* (1890), and other old books on pedal curves.

## Checking

One AI session found a first proof. A second one refereed it, filled a gap (s = π/2), and found the substitution u = cot((t − s)/2), the parabola and a closed form. A third one wrote this page, proved everything again and brought the closed form into the shape of Theorem 2. A fourth one refereed this page and compared Theorem 2 with the rolling motion by its own program, also close to s = 0, π/2 and π and for very flat ellipses. There has been no peer review.

```sh
sh check.sh        # about 15 seconds, needs Python 3.9 and mpmath
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) integrates the speed of the rolling motion, without the formulas above, and compares it with both theorems for 52 choices of (s, a, b), to 20 digits. It also measures polygons on the arch and tests the main identities of the proofs at random places ([check.out](check.out)). These are tests, not a proof. [figure.py](figure.py) draws the picture.

## Use of AI

The proofs, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Pons and White for the question.
