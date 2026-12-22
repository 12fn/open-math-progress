# Can equal masses rotate together without a mirror line?

> **Checking status (22 December 2026) — AI-generated, read by two AI referees, no human review.** The [referee](audit-opus/AUDIT.md) checked the five theorems and asked for a correction to the scope of the five-ring bound. That correction is in place. The [smaller thresholds](threshold.md) were written by that referee and checked by one more AI session. **Re-checked on our other machine by a separate AI session** (also Claude): it read the corrected text and the smaller thresholds, found no error, and proved all 55 certificates again with its own interval code. It checked the five-ring bound by hand only. There is no Lean formalization of these five theorems.

**Yes, for every order of rotation $`k\ge2`$.** Identical point masses in a plane can turn together under their own gravity. The pattern repeats after a turn of $`360^\circ/k`$, never after a smaller positive turn, and has no mirror line. The center is empty. For each $`k`$, **every sufficiently large multiple of $`k`$** works as a body count.

[Main proof](proof.md) · [Smaller thresholds](threshold.md) · [Small examples](certificates.md) · [Prior work and credit](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Referee report](audit-opus/AUDIT.md)

## In plain words

Imagine photographing the bodies from above. A regular pentagon looks the same after a turn of 72 degrees. It also looks the same in a mirror placed along any of five lines. Could gravity hold a rotating pattern together if all the mirror lines were gone?

Davide L. Ferrario found no examples with pure rotational symmetry in numerical tables and asked whether that held in general. James Montaldi asked whether equal masses can have cyclic symmetry without dihedral symmetry. The [earlier fourteen-body example](../equal-mass-central-configuration-half-turn/README.md) already answered the existence question. Its only nonidentity symmetry is a half-turn. Here we prescribe the exact order, and we can also count many different shapes at the same size.

The gravitational condition is called a *central configuration*. Gravity accelerates each body toward the center. The acceleration is proportional to the distance from the center, with the same constant for every body. This allows one angular speed for the whole pattern.

## Twenty masses and a turn of 72 degrees

![The four pentagons and a failed reflection across an axis of the blue pentagon](example.svg)

Take the [eighth certificate](checks/witnesses.txt#L8). The table shows one point from each orbit. Coordinates are rounded to six places and radii to three.

| Color | Horizontal | Vertical | Radius |
|---|---:|---:|---:|
| Blue | 2.067454 | 0 | 2.067 |
| Orange | −0.636382 | −0.637810 | 0.901 |
| Green | 1.873040 | 1.011665 | 2.129 |
| Purple | 1.710117 | 2.100431 | 2.709 |

Rotate each point through 72 degrees four times. Together with the starting points this gives $`4\times5=20`$ bodies. The colors just mark the orbits. All masses are equal. The lines just join points in the same orbit.

The radii differ, so a symmetry must keep each pentagon in place as a set. The blue one allows only the five rotations and five possible mirror lines. In the right panel a reflection in the horizontal line sends an orange point to the empty circle. Each other candidate reflection is this one followed by a rotation through a multiple of 72 degrees. So all five fail. Algebraically, for the orange representative $`z=x+iy`$, the imaginary part of $`z^5`$ lies between 0.422 and 0.423. A shared mirror would make it zero.

The rounded points illustrate the geometry. [Interval arithmetic](certificates.md) proves that the force equations hold at an exact solution within $`10^{-24}`$ of each coordinate in the full record. It also proves that the symmetry test survives that uncertainty.

## Exact statement

A *ring* means one orbit of $`k`$ points under the rotation. For $`k=2`$ it is an antipodal pair. Two rings can have the same radius. Write $`C_k`$ for the group of the $`k`$ rotations. The full group counts all distance-preserving maps of the plane that preserve the unordered set.

**Theorem 1, specialized to the pattern 123.** Let $`k\ge2`$ and $`m`$ be positive integers. If
```math
 N=k(m-6)\ge\max\{e^{10000},(6k)^{16}\},
```
there are $`mk`$ distinct unit masses with full group exactly $`C_k`$, none at the center. With the centroid at the origin their positions obey
```math
 \sum_{j\ne i}\frac{q_j-q_i}{|q_j-q_i|^3}=-\lambda q_i
 \quad\text{for every }i,\qquad \lambda>0.
```
The [separate estimate](threshold.md) reduces the sufficient condition to $`N\ge\max\{e^{94},(6k)^{11}\}`$, among other choices. These numbers are still enormous. The existence proof uses no numerical solutions.

## Why it works

Start with a large regular polygon of $`N`$ bodies. Outside it put a single body, a pair and a triple, in that order. Repeat this pattern in each of $`k`$ sectors. This adds $`6k`$ bodies.

The inner polygon can deform. Its average attraction puts the outer bodies near a common radius. Each pair or triple forms a short chain pointing roughly outward. Some displacements increase the energy and others decrease it. The proof maximizes over one set of displacements and minimizes over the others, including the gaps between chains. Bringing two groups too close costs too much energy, so the solution stays away from collisions.

The gaps let us read the group sizes from the points alone. A rotation must carry a triple to a triple, leaving at most $`k`$ possibilities. A mirror would turn 123 into 321. None of 123, 231 and 312 reads 321. This rules out every reflection.

## Other results and limits

| Result | Scope |
|---|---|
| [Number of shapes](proof.md#8-multiplicity-and-a-lower-bound-on-rings) | At fixed $`k`$, at least $`\exp(c_k m^{1/16})`$ shapes for some $`c_k>0`$ and every sufficiently large $`m`$, even identifying mirror images, changes of scale and relabelings. |
| [Two rings](proof.md#8-multiplicity-and-a-lower-bound-on-rings) | A mirror is unavoidable, even with a central mass. The Newtonian exclusion follows from [Yu and Zhang](https://arxiv.org/abs/1110.3375). |
| [Theorem 2](powers.md) | For every fixed potential $`r^{-s}/s`$ with $`s>0`$ and fixed $`k\ge2`$, all sufficiently large ring counts work without a central body. |
| [Theorem 3](certificates.md) | 55 interval certificates, including Newtonian orders 2 through 40 with at most seven rings (no central body for orders 2 through 10, one unit central body for orders 11 through 40). The six logarithmic certificates cover orders 2 through 7 with no central body. |
| [Theorem 4](vortices.md) | Equal planar vortices with potential $`-\log r`$ admit every exact $`C_k`$. Order 2 uses a certificate. The analytic argument works for $`k\ge3`$. |
| [Theorem 5](few-rings.md) | At least five noncentral rings are necessary for all sufficiently large Newtonian orders, with no central body or with one central body of the same unit mass. The threshold in this lower bound is unspecified. |

The [list](checks/checks.txt) also includes two inequivalent 13-body examples of order 2 and a 19-body example of order 3, all with one body at the center. Four rings suffice at orders 5 and 6 without a central body. The least possible number of rings is open here. We make no claim about orbital stability or configurations in space.

## Credit and verification

The questions come from [Ferrario, Remark 3](https://arxiv.org/pdf/math/0204198#page=9) and [Montaldi, §3.1](https://arxiv.org/pdf/1408.5854#page=8). The [prior-work review](PRIOR_WORK.md) found no earlier general theorem covering every order. The earlier page's Lean proof checks the equations, distinctness, centroid, location and exact symmetry of its fourteen bodies. It does not cover the family, the thresholds or the certificate list here.

Run `bash verify.sh` from this folder with Python 3.10 or later. It uses no network. The standard library suffices for all 55 interval proofs, 16 tests with altered data, and the scalar inequalities for both size bounds. With mpmath it also checks the circular averages numerically and repeats the referee’s original threshold calculation. The scripts do not check the analytic arguments. To repeat just the certificates, run `(cd checks && python3 check.py)`.
