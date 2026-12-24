# Which playground slide is the slowest?

**In short.** A slide without friction goes from a platform down to a point on the ground. It may be straight or sag, but it never bulges upwards and never dips below the ground. The *fastest* slide is famous: it is a piece of a cycloid, the curve that a point on the rim of a rolling wheel draws, turned upside down. Which one is the *slowest*? A. G. Ramm (1999) conjectured the answer, and **it is true**.

- **Long slides:** if the base is at least 4/3 of the height, the straight slide is the slowest.
- **Short slides:** if the base is shorter than 4/3 of the height, the worst case is the corner: straight down, and then along the ground. It is only a limit. Real slides come as close to its time as you like, but all of them are faster.
- **The switch is the 3-4-5 triangle.** With the height 3 and the base 4 the straight slide and the corner take the same time.
- **The fastest slide** in this class is an arc of a cycloid. If the base is longer than π/2 times the height, it is half an arch of a cycloid and then the ground.

![Left: four slides, 2 m high and 2 m long, with their times: the corner 0.958 s, straight 0.903 s, half a metre of free fall and then straight 0.851 s, the cycloid 0.824 s. Right: how much slower than the fastest slide the corner and the straight slide are; the curves cross where the base is 4/3 of the height, at about 15 percent.](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is true. Proved by hand ([PROOF.md](PROOF.md)). All three parts of the conjecture are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof. The proof, the Lean file and this page were made by AI sessions, and the directing session checked the formula for the two-piece slides and the switch at 4/3. A further AI session (also a Claude model) refereed the page on 24 December 2026. It checked every step, proved the inequality for the two-piece slides in a second way, compiled the Lean file, compared the Lean statement with the paper, and tested about 190,000 random slides with its own program. It found no error in the proof and corrected some wording. No human expert has checked it. We found no earlier proof in the places searched, see [prior work](#prior-work).

## An example by hand

Measure lengths in units of the height, and choose the unit of time so that the speed at the depth h is √h. A straight piece of the length L then takes the time 2L/(v + w), where v and w are the speeds at its ends.

Take a base of the same length as the height, b = 1.

- **Straight.** The length is √2. The speed grows from 0 to 1. So the time is 2√2 = 2.828.
- **Corner.** The drop has the length 1 and takes the time 2. The way along the ground has the length 1 and the speed 1. Together 3. (We assume that no speed is lost in the corner.)
- **A drop to the depth 1/4, and then straight.** The drop takes 2 · (1/4)/(1/2) = 1. The rest has the length √(1 + 9/16) = 5/4, and the speed grows from 1/2 to 1. So it takes 2 · (5/4)/(3/2) = 5/3. Together 8/3 = 2.667.

The slide in the middle is faster than both ends. This is the reason for the theorem: a mixture of the two extreme slides is always better than the worse one of them.

**The switch.** For b = 4/3 the straight slide has the length 5/3 and takes 10/3. The corner takes 2 + 4/3 = 10/3 too.

**In seconds.** For a height H the unit of time is √(H/(2g)). For H = 2 m and g = 9.81 m/s² it is 0.319 s:

| base | fastest | straight | corner | slowest |
|---|---|---|---|---|
| 1.00 m | 0.694 s | 0.714 s | 0.798 s | corner |
| 2.00 m | 0.824 s | 0.903 s | 0.958 s | corner |
| 2.67 m | 0.927 s | 1.064 s | 1.064 s | both |
| 3.14 m | 1.003 s | 1.189 s | 1.140 s | straight |
| 4.00 m | 1.140 s | 1.428 s | 1.277 s | straight |
| 6.00 m | 1.459 s | 2.019 s | 1.596 s | straight |

Real slides have friction and take longer.

## What was asked

**A. G. Ramm**, *Inequalities for brachistochrone*, Mathematical Inequalities & Applications 2 (1999), 135–140, [free PDF](https://files.ele-math.com/articles/mia-02-11.pdf). From the abstract:

> "Let A = (0, 1) and B = (b, 0) be the initial and final points, and y = y(x) joins A with AB, y″ ⩾ 0, 0 ⩽ y(x) ⩽ y₀(x), where y₀(x) is the straight line joining A and B. Denote by S the set of such y(x). Let P be the polygon consisting of two segments of straight lines: A0 and OB, where 0 = (0, 0) is the origin. [...] Let T₀ := T(y₀) = 2√(1 + b²), T_P := T(P) = 2 + b. It is conjectured that:
> 1) if 0 < b < 4/3 then T(y_br) ⩽ T(y) < T_P, y ∈ S,
> 2) if 4/3 ⩽ b ⩽ π/2 then T(y_br) ⩽ T(y) ⩽ T₀, y ∈ S,
> 3) if b > π/2 then T(P_br) < T(y) ⩽ T₀, y ∈ S
>
> where y_br = y_br(x) ∈ S is the classical brachistochrone curve. For b > π/2 this curve probably degenerates into P_br, the brachistochrone curve which joins A and (π/2, 0) and the straight line joining (π/2, 0) and (b, 0)."

The slides in S are smooth inside (0, b): they have two continuous derivatives (formula (1.6) of the paper), so slope and curvature change without jumps. We take "joins" to mean that the slide is continuous, also at the start. Without this the lower bounds would be false: a curve that jumps from A to the ground at x = 0 has the integral T = b, because the integral does not see the fall.

## The answer

**Theorem.** All three statements are true. The upper bound holds for all convex slides, also for those with corners:

time ≤ max(2√(1 + b²), 2 + b),

and for every b this is the best possible bound. For b ≥ 4/3 only the straight slide reaches it. For b < 4/3 no slide reaches it.

The fastest time is θ/sin(θ/2) for b ≤ π/2, where θ is the angle with b = (θ − sin θ)/(1 − cos θ). For b ≥ π/2 it is b + π/2.

**The idea of the proof.** Choose a point of the ground below the slide at random, and draw the tangent from it to the slide. The tangent touches the slide at some depth. Now replace the slide by a simpler one: a free fall to this depth, and then straight to the end. We prove that the slide takes at most as long as these *two-piece slides* take on average. The reason is a general rule, Jensen's inequality: for a convex quantity, the value at an average is at most the average of the values. The time is such a quantity, if one describes the slide by the horizontal place at each depth. So only the two-piece slides are left. Their time is 2t + 2√((1 − t)² + b²/(1 + t)²), where t² is the depth of the free fall. The triangle inequality shows that this is never more than the larger one of the two values at the ends t = 0 (straight) and t = 1 (corner).

That no slide is faster than the curve named above follows, for each b, from one standard inequality (Cauchy).

## What is known and what is added

- **From the paper:** the question, the numbers 4/3 and π/2, the two extreme curves, and the proof that the straight slide is not the slowest for b < 4/3. The paper also argues that the time has at most one critical point, and that there is none for b > π/2. For the upper bound it then compares two curves at the boundary of the class and says "we would like to conclude". Its last section repeats the bounds as a summary.
- **Known before in substance:** the lower bound. That a cycloid is the fastest curve is classical, and the use of convexity for it is also known, see P. Kosmol (1984). For b > π/2, where the slide ends with a piece along the ground, the paper has the curve as a conjecture. The same short inequality proves this case, and we do not claim that it is unknown.
- **Not found elsewhere:** a proof of the upper bound, and the reduction to two-piece slides.

This is a small result with a short proof.

## Prior work

**The search (24 December 2026).** We found no earlier proof of the upper bound in these places:

- zbMATH: papers with "brachistochrone" in the title since 1999 (85 entries, judged by title; a few titles are hidden there for licence reasons), and searches together with the words convex, inequality, bounds and maximum (in the longest list we saw the first 40 of 55 entries). Only Ramm's paper itself is on this question;
- DataCite: records on the brachistochrone with words about convexity, inequalities and slowest curves, and records with Ramm as an author. arXiv records were searched through DataCite. We judged most hits by their titles;
- OpenCitations: no citing papers listed (so its list is not complete, see below);
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**A paper that cites the source.** The web search found one: P. A. F. Cruz and D. F. M. Torres, *Evolution Strategies in Optimization Problems* (2007), [arXiv:0709.1020](https://arxiv.org/abs/0709.1020). We read it. Its Section 2.2 writes that the three inequalities "hold", with Ramm's paper as the source; there they are a conjecture. Then it tests the fastest slide for b = 2 with a random search. The best slide found is about 0.5 percent slower than the cycloid with the ground. The authors write that this supports the conjecture for b > π/2. The paper has no proof of the inequalities and no test of the upper bound.

**Related work.**
- P. Kosmol, *Bemerkungen zur Brachistochrone*, Abh. Math. Semin. Univ. Hamburg 54 (1984), 91–94, [doi:10.1007/BF02941443](https://doi.org/10.1007/BF02941443), turns the classical problem into a convex one. We know only the review.
- P. G. Ciarlet and C. Mardare, *On the brachistochrone problem*, Commun. Math. Anal. Appl. 1 (2022), 213–240, [doi:10.4208/cmaa.2021-0005](https://doi.org/10.4208/cmaa.2021-0005), prove that the fastest curve exists and is unique among general curves. We know only the summary.
- Z. Ahmed and A. N. Joseph, *An interesting track for the Brachistochrone*, [arXiv:2010.15514](https://arxiv.org/abs/2010.15514), compute the times of some families of curves for b = 1, together with the corner and the straight track. We read it. It has no statement about all convex slides. For very small exponents the paper gives a time below that of the cycloid, and it discusses this jump. By the lower bound here, it cannot be the true time of a slide that starts at rest. The authors also call it unphysical: such a track is practically a jump, and the numerical integral misses the fall.

**Not searched:** GitHub, Crossref and Google Scholar.

## Checking

```sh
sh check.sh             # about two seconds, needs Python 3.9
```

[check.py](check.py) checks the examples above exactly. Then it tests the main steps of the upper bound and the lower bound with floating-point numbers on 20,000 random polygons, and the times of the cycloids. At the end, five false statements must be recognised as false ("planted errors" in the output, [check.out](check.out)). These are tests and not proofs. The folder [lean/](lean/) has the proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. Three statements about uniqueness are proved by hand only: the straight slide is the only slowest one for b ≥ 4/3, the fastest slide is the only fastest one, and each b ≤ π/2 has only one angle θ. [picture.py](picture.py) draws the picture.

## Use of AI

The proof, the Lean file, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite A. G. Ramm for the question.
