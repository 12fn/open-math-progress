# At which heights does a star tensegrity hold itself in shape?

> **Checking status (22 December 2026):** AI-generated, read by two AI referees, no human review. The proofs were written by an AI agent (OpenAI GPT-6.3 Astra, via Codex) and refereed by a separate Claude session, which found no error in the formulas and asked for corrections to scope and wording, all applied. **Re-checked on our other machine by a separate AI session:** it went through the proofs here and in the first two additions by hand, tested them with its own programs, found no mathematical error and asked for two wording changes, both applied. It did not read the cited papers. The third addition was written after these checks and carries its own status. **There is no Lean proof of any result on this page.**

**For a star tensegrity with a member between its two centres we give the exact set of heights at which it is prestress stable. This set can have gaps: up to three separate ranges of heights occur, and never more. For the star without that member we prove that it is locally rigid exactly above a critical height, and that at or below that height it can really move.** Prestress stable is a technical term for an ideal model. It holds for a small enough tension and is not a safety criterion (see [below](#what-stable-means-here)).

**Links:** [proof](proof.md) · [three additions](additions.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md) · [solver](heights.py) · earlier page: [how tall must a star tensegrity be?](../dihedral-star-tensegrity-stability/README.md)

## In plain words

A **tensegrity** is a structure of stiff struts and tight cables. The struts push, the cables pull, and the struts need not touch each other. The tension put into it holds it in shape.

A **star tensegrity** has two level rings of $`n`$ points, one above the other. Each ring has a centre point, tied to the points of its ring by cables like the spokes of a wheel. Each upper point is joined to the lower ring by one strut and one cable. The cable goes $`v`$ points further round than the strut. The upper ring is turned by just the angle at which all forces balance.

One may add **one more member between the two centres**. It carries a force only if the centres are moved out of the planes of their rings. Call this distance the offset $`g`$. It is positive if both centres are moved outwards, and the extra member is then a strut. It is negative if they are moved inwards, and the member is then a cable.

**Why does the height matter?** The lengths of the members alone do not fix such a structure. It has small motions that, to first order, change no length. Only the tension can push back against them, and whether it does depends on the shape. Without a centre member there is one critical height: the test fails up to it and passes above it. One could expect the same with a centre member. In fact a star can pass, then fail when it is made taller, and then pass again.

**What happens when the test fails?** Failing it does not prove that a structure can move, because effects of higher order might still hold it. For the star without a centre member we show that it does move. It has a continuous motion that keeps every length exactly. With a centre member under force it moves too, at every height where the test fails, except possibly at the few heights where the two sides of the test are exactly equal.

## A worked example

Take four points in each ring, $`v=1`$, radius 1, and both centres moved 0.21 inwards, so $`g=-0.21`$. The centres must not meet or pass each other, so the height must be more than 0.42.

| height | result |
|---|---|
| above 0.42, up to about 0.45224626 | prestress stable |
| from there to about 0.60347028 | not prestress stable |
| above about 0.60347028 | prestress stable |

The two changes are at exact algebraic numbers $`H_1`$ and $`H_2`$ with

```math
0.45224626<H_1<0.45224627,\qquad 0.60347028<H_2<0.60347029 .
```

At $`H_1`$ and $`H_2`$ themselves the star is not prestress stable. To find them, put $`K=H/0.21-1`$ and $`U=5000/441`$. The star is prestress stable exactly when $`K>1`$ and

```math
K^6+2UK^4-U^2K^2+U^2>0 .
```

The [proof](proof.md) (section 3) lists exact whole-number values at eight heights, so this example can be checked by hand.

## What stable means here

In this file "stable" always means prestress stable in this ideal model. It guarantees a stable equilibrium only when the prestress is small enough relative to the member stiffness. It is weaker than super stability and gives no safety margin. Member strength, strut buckling, cable slackening, joint size, member contact, imperfections and loads are not considered. **These results are not a design or safety criterion for a real structure.** We studied no real structure. For example, the lowest range for $`n=64`$ below is a nearly flat star less than 0.0072 radii high.

In the technical definition, one looks at all small motions that do not lengthen a cable or shorten a strut to first order. The star is prestress stable if some set of balanced forces, pulling in cables and pushing in struts, gives positive energy on every such motion, apart from moving the whole structure as a rigid body.

## Exact statements

The radius of both rings is 1. $`H>0`$ is the distance between the ring planes, and the centres are at heights $`H+g`$ and $`-g`$. Joints are points and there are no loads. The turn between the rings is the one that balances the forces, chosen anew at each height. Take $`n\ge3`$ and $`1\le v\le n/2`$. Put

```math
a=\sin^2(\pi v/n),\qquad d=1-a,\qquad b=\sin^2(\pi\lfloor n/2\rfloor/n),\qquad
H_*=\sqrt d\,\sqrt{\frac{\sqrt{1+b\,(b/a-1)}-1}{b}} .
```

If $`n`$ and $`v`$ have a common factor, parts of the star can turn separately. Then it is never prestress stable, with or without a centre member. From here on let $`\gcd(n,v)=1`$.

**Theorem A (with a member between the centres).** A balanced shape needs $`H+2g>0`$. For $`g\ne0`$ let $`\epsilon=1`$ if $`g>0`$ and $`\epsilon=-1`$ if $`g<0`$, and put $`U=d/g^2`$ and $`K=H/|g|+\epsilon`$. The allowed heights are those with $`K>1`$. At such a height the star is prestress stable if and only if

```math
a\,[U(K-\epsilon)+2Kd]\,[U(K+\epsilon)+2K(K^2-d)]
> b\,(K^2-1)\,\big[(U-\epsilon dK)^2-aK^2(K^2-d)\big] .
```

The difference of the two sides is a polynomial of degree six in $`K`$. For $`g=0`$ the star is prestress stable if and only if $`H>H_*`$. Moreover:

1. **There are at most three separate ranges of prestress stable heights, and three do occur.** For $`g=1/\sqrt2`$ there are exactly three whenever $`a\le1/256`$, which includes every $`n\ge51v`$.
2. **With inward offsets there are at most two ranges, and two do occur**, as in the example above.
3. For $`g\ne0`$ there is an open interval of prestress stable heights at each end of the admissible domain.
4. A gap can be a single height. For $`n=4`$, $`v=1`$ this happens exactly when $`|g|=g_0`$, where $`g_0=r\sqrt{1+r}\approx0.2373`$ and $`r=(\sqrt7-2)/3`$. For smaller nonzero offsets there is one gap of positive width, and for larger ones none.
5. If the two signed offsets differ, no equilibrium stress of the required signs exists, so no height is prestress stable.

[Section 4 of the proof](proof.md) also gives a test that finds the number and kind of the gaps from $`n`$, $`v`$ and $`g`$ alone, without searching over heights.

**Three ranges, with numbers.** For $`n=64`$, $`v=1`$ and $`g=1/\sqrt2`$ the star is prestress stable for $`0<H<H_1`$, for $`H_2<H<H_3`$ and for $`H>H_4`$, where

| end | more than | less than |
|---|---:|---:|
| $`H_1`$ | 0.00717296 | 0.00717298 |
| $`H_2`$ | 0.49952729 | 0.49952730 |
| $`H_3`$ | 1.01309737 | 1.01309738 |
| $`H_4`$ | 11.92615234 | 11.92615235 |

**Theorem B (without a member between the centres, $`g=0`$).** For $`\gcd(n,v)=1`$, the star is locally rigid exactly for $`H>H_*`$. This holds for the cable-strut star and hence also for the bar version. If $`\gcd(n,v)>1`$ it has a finite motion at every height.

*Locally rigid* means that no other shape nearby respects the members, apart from moving the whole structure. At every height $`0<H\le H_*`$ there is a real analytic motion that keeps every member length exactly and changes the shape from the first moment. Thus the flex survives even if every cable and strut of this star is replaced by a bar. The motions constructed here change the distance between the centres, so they say nothing about a star with a centre bar, including one with $`g=0`$.

If $`H_*=0`$, which happens exactly for odd $`n`$ and $`v=(n-1)/2`$, the star is locally rigid at every height.

## Three additions, less checked

Three results were added later, each written by one AI session and checked by another. They are in a separate file, [additions.md](additions.md), and are not covered by the referee report.

* **A bar between the centres at zero offset.** Below $`H_*`$ the star still moves, now with the centres at a fixed distance. Exactly at $`H_*`$ it depends on the star. For even $`n`$ it moves if $`v/n<0.244849\ldots`$ and is locally rigid if $`v/n`$ is larger.
* **Three ranges for smaller stars.** They occur already for $`n=28`$, $`v=1`$, $`g=0.734`$. A numerical scan found none for $`n\le27`$.
* **A centre member under force.** Where the test of Theorem A fails with a strict inequality, the star has a finite motion that keeps every length. So the gaps are real: there the star can move. Written by one AI referee and checked by one more AI session; no human review. The mechanism is due to Li, Leonte, Santangelo and Holmes-Cerfon ([arXiv:2503.14807](https://arxiv.org/abs/2503.14807), Theorem 1).

## Why it works

**Theorem A.** The balance of forces fixes the force in every member up to one common factor. The small motions split into waves around the ring, and each wave gives a 2 by 2 matrix. One wave is always the first to fail. Its determinant gives the polynomial of degree six. By Descartes' rule of signs it has at most four roots in the allowed range. Every gap uses up two of them, so there are at most two gaps and three ranges.

**Theorem B.** The struts and crossing cables form one closed loop around the axis. If the ring points move up and down and the radii follow so that the spokes keep their length, only one equation remains: the loop must close. Below $`H_*`$ a wave together with a movement of the centres solves it. At $`H_*`$ the leading terms vanish, and the proof goes to fourth order.

## What the paper says

The structures come from J. Y. Zhang, S. D. Guest, R. Connelly and M. Ohsaki, [*Dihedral ‘star’ tensegrity structures*](https://doi.org/10.1016/j.ijsolstr.2009.05.018), *International Journal of Solids and Structures* 47(1) (2010), 1–9. We quote the [author preprint](https://www3.eng.cam.ac.uk/~sdg/preprint/Star.pdf) of 10 September 2008.

The paper proves the super-stability condition for the star without a centre member. It conjectures, from numerical work, that indivisible stars are prestress stable when height/radius is large enough, and reports numerical evidence that the same holds with a centre member. The upper range found here agrees with that for every fixed offset. **The paper does not claim a single threshold for the centre-linked star, so the gaps found here do not contradict it.** It says that a proof for these stars "is complicated by the existence of an additional parameter, the distance between the centre nodes" (§5, p. 14). It uses the same offset at both centres. Unequal offsets are our addition.

## Credit

* **The structures, the test for prestress stability and the conjecture that tall stars are stable** are from the 2010 paper above.
* **Partly known for the star with a centre member.** Jingyao Zhang's 2007 thesis, [*Structural Morphology and Stability of Tensegrity Structures*](https://hdl.handle.net/2433/49132), chapter 8, already has the forces for equal offsets with the sign of the force in the centre member, the case where $`n`$ and $`v`$ have a common factor, and numerical results for $`n=4`$ at offset zero and at one fixed height.
* **Partly known for the star without one.** The motions for a common factor and the family with $`H_*=0`$ are in the thesis and the 2010 paper. That prestress stable structures are rigid is a theorem of [R. Connelly and W. Whiteley](https://doi.org/10.1137/S0895480192229236) (1996).
* **One paper seems to say the opposite of Theorem B.** [K. Kawaguchi and T. Kawata](https://doi.org/10.3130/aijs.73.1561) (2008) report no finite mechanisms for stars with $`v=1`$. We think that their test, which looks for null vectors of a matrix, misses the motions of low stars. [PRIOR_WORK.md](PRIOR_WORK.md) explains this. We have not asked the authors.
* **The mechanism behind the motions with a centre member under force** is Theorem 1 of X. Li, M. Leonte, C. D. Santangelo and M. Holmes-Cerfon, [arXiv:2503.14807](https://arxiv.org/abs/2503.14807) (2025). We check its conditions for these stars.
* **From our own [earlier page](../dihedral-star-tensegrity-stability/README.md):** the formula for $`H_*`$, the determinant behind Theorem A (in a referee's note), and a first numerical version of the example with $`g=-0.21`$.
* **What we did not find elsewhere:** the exact set of stable heights at a fixed nonzero offset, the bounds of three and two ranges with examples that reach them, and the motions of every indivisible star at all heights up to and including $`H_*`$.

Our search was limited, and we do not claim to be first.

## Limits

* The model is ideal, as described under [what stable means here](#what-stable-means-here). Nothing is said about collisions between members, strength or loads.
* For a star with a centre member under force, finite motions are shown where the test fails strictly. Nothing is shown at the at most four heights where $`P(K)=0`$. The case $`g=0`$, $`H\le H_*`$ with a centre bar is treated in [additions.md](additions.md).
* The offset $`g`$ is held fixed while the height changes. If it changes with the height, the ranges are different.
* Stars with several members between the rings at each point, and the largest tension a star can carry, are not treated.
* The programs check identities, signs and examples. The general statements rest on the written proofs.

## Running the checks

From this folder, run `bash verify.sh`. The main checks need only the standard library of Python 3 (we used 3.12) and take a few seconds. Three optional steps, for [additions.md](additions.md) and [PRIOR_WORK.md](PRIOR_WORK.md), need sympy, mpmath, numpy and scipy, and take about a minute. If these packages are missing, the script says what it skips. Set `PYTHON` to use another interpreter.

| Command | What it does |
|---|---|
| `python3 heights.py 4 1 -0.21` | Prints certified ranges for $`n=4`$, $`v=1`$, $`g=-0.21`$. |
| `python3 heights.py 64 1 0.5 --square` | The same for $`n=64`$, $`v=1`$ and offset $`\sqrt{0.5}`$. |
| `bash verify.sh` | Runs all checks below except the last two. |
| `checks/algebra.py` | The identities behind Theorem A, in exact arithmetic. |
| `checks/ranges.py` | The test of section 4 against a second method at 200 choices of parameters, and the numbers for $`n=4`$ and $`n=64`$. |
| `checks/framework.py` | 21 complete structures built from coordinates, in exact arithmetic. |
| `checks/flex.py` | The series behind Theorem B, derived in a second way. |
| `checks/closure.py` | Actual finite displacements for five stars, with interval arithmetic. |
| `checks/solver.py` | The solver against the numbers on this page and on the earlier page. |
| `checks/small_stars.py` | Three ranges for $`n=28`$ to $`33`$, exact signs. |
| `checks/centre_bar.py` | Optional. The centre bar at the critical height. |
| `checks/centre_bar_shapes.py` | Optional. The same with shapes built from coordinates, floating point. |
| `checks/null_vectors.py` | Optional. Compares our test with that of a 2008 paper, floating point. |
| `checks/small_star_scan.py` | Not run by the script. The numerical scan for $`n\le30`$, about a minute. |
| `second-reading/star_motions.py` | Not run by the script. Builds stars with a centre member under force from coordinates and finds shapes with the same lengths where the test fails ([additions.md](additions.md), section 3). Floating point, needs numpy, about 20 seconds. |

The last program was written by the session that checked section 3 of [additions.md](additions.md), and tidied for this page. Its output is in [second-reading/star_motions.log](second-reading/star_motions.log). The referee's programs and their outputs are in `audit-opus/`. They need numpy, scipy, sympy and mpmath, are started from inside that folder, and are not part of `verify.sh`. With `OMP_NUM_THREADS=1` set, `full_framework.py` takes about half a minute. With many threads it can take far longer.
