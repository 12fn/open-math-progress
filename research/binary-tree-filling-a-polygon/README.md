# A binary tree with branches of equal length fills a regular polygon

**First, what was known.** The limit shape on this page is an immediate case of a theorem of Krystyna Ziemian on *rotation sets* (*Rotation sets for subshifts of finite type*, Fundamenta Mathematicae 146, 1995, 189–201; we have not seen the article itself). A short proof is in Theorem 5.6 of Michael Burr, Martin Schmoll and Christian Wolf, [arXiv 1706.07973](https://arxiv.org/abs/1706.07973). In that language the long-run averages of a walk on a graph fill the convex hull of the averages over the simplest closed walks. We did not find this applied to trees. This page does that, gives a direct proof with an explicit error bound, and describes the polygon.

**In short.** Draw a trunk of length 1. At its end draw two branches of length 1, one turned to the left and one to the right by a fixed angle θ. Do the same at the end of every branch, and so on, n times. This gives $`2^n`$ end points, many of which coincide. In 2017 Nick Mendler and Vincent J. Matsko looked at a picture with θ = 360°/7 and n = 20. It looked like a filled regular heptagon. They conjectured that for θ = (p/q) · 360°, with p/q in lowest terms, the end points become denser and denser in a regular q-gon.

**This is true for every q ≥ 3**, if the picture is scaled by 1/n so that it keeps its size. The polygon has its centre at the foot of the trunk and the corner radius |cos(θ/2)|. Every end point is close to the polygon, and every place in the polygon is close to an end point: the distance is at most (2q + 11)/n.

**One caution.** This is about the *set* of end points. It does not say how many of the $`2^n`$ branches end where. In fact almost all of them end near the middle.

![Left: the tree with angle 360/7 degrees after four branchings. Middle and right: the end points after 10 and 20 branchings, scaled, with the outline of a regular heptagon](figure.svg)

The picture is made by [figure.py](figure.py).

**An example to check by hand: right angles, q = 4.** Put the foot of the trunk at 0 and let the trunk point to the right, to the place (1, 0). Every branch turns by 90°. So the branches are vertical, horizontal, vertical, … in turn, and each time both opposite directions are allowed. Let n be even.

- There are n/2 vertical steps, each up or down, and n/2 horizontal steps, each left or right, in all combinations.
- So the end points are exactly the points (1 + a, b), where a and b are sums of n/2 numbers ±1. This is a square grid with spacing 2, from −n/2 to n/2 in both directions, moved by 1.
- Scaled by 1/n it fills the square with the corners (±1/2, ±1/2). The corner radius is $`1/\sqrt2=\cos45°`$.
- **The caution:** for n = 20 there are only 11 · 11 = 121 different end points. Each corner of the grid is reached by one branch, the middle by 252 · 252 = 63,504 of the 1,048,576 branches.

> **Checking status (23 December 2026):** short hand proof, with a computer test. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound with fixes": one false remark on the case q = 1 was corrected, and the constants, the caution above and the reference to Ziemian were added. Every step was worked through again when this page was written, which gave a slightly smaller constant. After that a further AI session refereed the whole page once, with its own programs, and found no error. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** see the first lines and [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md). We found no earlier answer to the conjecture itself. The search was short. zbMATH and Crossref could not be searched. GitHub code and issues were searched by the authors' names and the topic, with nothing found.

## The source

Nick Mendler and Vincent J. Matsko, *Symmetric Binary Trees with Branching Ratios Larger than 1*, Bridges 2017 Conference Proceedings, 507–510, [PDF](https://archive.bridgesmathart.org/2017/bridges2017-507.pdf). The set of all end points after n branchings is called a *canopy* there (p. 507). On p. 509:

> We conjecture that when the branching angle θ is p/q · 360°, with p/q in lowest terms, the canopy rendered to an iteration depth of n with branching ratio equal to 1 will become denser in a regular q-gon as n gets larger and larger.

Just before, the authors ask how to extend their scaling to r = 1, and whether the limit shape can be characterised.

- **The scaling is already in the paper.** On p. 508 a picture of depth n is scaled by $`\bigl(\sum_{i=0}^n r^i\bigr)^{-1}`$. For branching ratio r = 1 this is 1/(n + 1). We use 1/n, which makes no difference for the limit.
- **How we read "denser in a regular q-gon":** the scaled canopies converge to the full q-gon in the Hausdorff distance. That is the largest distance that a point of one set can have from the other set.

## What is proved

The foot of the trunk is 0, and the trunk points in the direction of the positive real axis. $`C_n`$ is the set of the end points after n branchings.

**Theorem 1.** Let θ = (p/q) · 360° in lowest terms with q ≥ 3. Let P be the regular q-gon, with its interior, that has the corners

```math
m_j=\cos\frac\theta2\;e^{i\theta(j+1/2)},\qquad j=0,1,\dots,q-1 .
```

Then every point of $`C_n`$ is at most q away from nP, and every point of nP is at most 2q + 11 away from $`C_n`$. So the Hausdorff distance between $`C_n/n`$ and P is at most (2q + 11)/n, for every n ≥ 1.

- **The order 1/n is right** for q = 3, 4 and 6, where all end points lie in a fixed grid.
- **Position.** Let 0 < p < q/2 (p and q − p give the same tree). If p is odd, a side of the polygon faces the direction of the trunk. If p is even, a corner points in this direction.
- **Size.** The corner radius is cos(πp/q). For q = 7 it is 0.901, 0.623 and 0.223 for p = 1, 2, 3.
- **The two small cases.** For q = 1 all branches lie on one line, and the only end point is n + 1. For q = 2 the only end point is 1 (n even) or 0 (n odd). There is no polygon.

**Theorem 2 (all other angles).** If θ/360° is irrational, $`C_n/n`$ converges to the full disc with centre 0 and radius |cos(θ/2)|.

**Theorem 3 (the caution).** Let θ be no multiple of 180°. The mean of the squared distance from the point 1, over all $`2^n`$ branches, is at most n(1 + |cos θ|)/(1 − |cos θ|). So typical distances are of order √n, not n. After scaling by 1/n almost all branches end near 0.

The proofs are in [PROOF.md](PROOF.md).

## How the proof works

- **Only the direction counts.** The k-th branch has the direction $`e^{i\theta s_k}`$, where $`s_k`$ goes up or down by 1 at each branching. Modulo q this is a walk around a circle with q places.
- **Every walk falls apart into simple loops.** One kind is a step there and back, with the mean value $`m_j`$. The other is a full turn, with the sum 0. So the mean of a long walk is close to a mean of corners, that is, to a point of P.
- **Every point can be reached.** Write it as a weighted mean of at most three corners, and go back and forth at these three places for the right fractions of the time.

## What is not proved

- We give no rate for irrational angles.
- Whether the *unscaled* end points become dense in the plane for q different from 3, 4 and 6 was not studied.

## Check it yourself

```sh
sh check.sh        # about one second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) lists all end points for ten angles and measures their distance from nP. For twelve angles it builds the walks of the proof for 1,500 points of the polygon. It also tests the position, the small cases, the grid of the hand example and the formula for the mean square ([check.out](check.out)). check.sh also draws the picture again. The programs use floating point numbers and test finitely many cases. The theorems rest on the proofs.

## Not checked

- **Not seen:** Ziemian's article. It is cited here through arXiv 1706.07973, where the theorem was read.

## Use of AI

The notes, the programs, the picture, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Mendler and Matsko for the question, and Ziemian for the theorem behind the limit shape.
