# How tall must a star tensegrity be to hold itself stable?

> **Checking status (22 December 2026):** AI-generated, read by two separate AI referees, no human review. Lean checks the sufficient height for all sizes. The exact critical height is a paper proof only. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error and asked for corrections to the tests, credit and wording, all applied. Re-checked on our other machine by a separate AI session: sound. It recomputed the critical height from full frameworks for all 63 indivisible stars with $`3\le n\le20`$ and agrees with the formula. That session did not open the cited papers.

**Result.** A tensegrity is a structure of struts and tight cables in which the struts do not have to touch. Zhang, Guest, Connelly and Ohsaki studied a family of them, the dihedral stars, and conjectured in 2010 that every star that does not fall apart into separate pieces is prestress stable if it is tall enough for its radius. They had proved this for one infinite subfamily and had numerical evidence for the rest. We prove it for all of them, for the basic star without a member between the two centres. We also give the exact critical height by a formula: above it the star is prestress stable, and at or below it the star is not.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [Lean file](lean/Star.lean) · [what the Lean theorem says](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md) · [referee's extension, since rederived on a later page](audit-opus/EXTENSION.md)

## In plain words

Take two level rings of $`n`$ points each, one above the other. Put one extra point at the centre of each ring and tie it to the points of its ring by cables, like the spokes of a wheel. Then join the two rings. Each upper point gets one strut to a lower point, and one cable to the lower point $`v`$ places further round. The upper ring is turned by just the right angle, so that all cables can pull and all struts can push with every point in balance. Nothing joins the two centres.

Such a structure is not stiff because of its bars alone. It has small motions that, to first order, change no length. What holds it in shape is the tension put into it. It is called *prestress stable* if this tension pushes back against every one of these motions, apart from moving the whole structure as a rigid body.

A very low star fails this test, except in one special family. A tall one passes. The question is where the change happens, and whether it always happens. The answer depends only on $`n`$, $`v`$ and the ratio of height to radius.

**Small examples.** With three struts, every height works. With four struts the height must be more than about 0.455 times the radius. With six struts and $`v=1`$ it must be more than $`\sqrt3/2\approx0.866`$ times the radius.

## Exact statements

Let $`R`$ be the radius of the rings and $`H`$ the distance between them. Take

```math
n\ge3,\quad 1\le v\le n/2,\quad \gcd(n,v)=1,\qquad h=H/R,\quad \phi=\pi v/n,\quad s=\sin\phi,\quad c=\cos\phi .
```

The condition $`\gcd(n,v)=1`$ says that the star is *indivisible*: the struts and crossing cables form one closed circuit. The coordinates are in [proof.md](proof.md), section 1.

**Theorem 1 (sufficient height).** The star is prestress stable whenever $`h>c/\sqrt s`$.

**Theorem 2 (critical height).** Put $`A=\sin^2\phi`$ and $`B=\sin^2(\pi\lfloor n/2\rfloor/n)`$. The star is prestress stable if and only if

```math
h>h_*,\qquad h_*=c\,\sqrt{\frac{\sqrt{1+B\,(B/A-1)}-1}{B}} .
```

What follows from the formula:

* **Zero exactly in the known family.** $`h_*=0`$ exactly when $`n`$ is odd and $`v=(n-1)/2`$. The authors had already proved that these stars are stable at every height.
* **At the critical height.** If $`h_*>0`$, then at $`h=h_*`$ there is a motion that is not rigid and that the tension does not resist.
* **Below it the failure is physical.** For $`h<h_*`$ there is a motion that changes no length to first order and has negative stress energy. The stiffness of the material does not act on it. So no elastic material and no level of tension makes the tangent stiffness positive.
* **Dependence on the shape.** For fixed $`n`$ the critical height falls as $`v`$ grows. For fixed $`v`$ it rises with $`n`$, and it behaves like $`\sqrt{n/(\pi v)}`$ for large $`n`$. No single height works for all stars.

### The sentence we prove

The source is J. Y. Zhang, S. D. Guest, R. Connelly and M. Ohsaki, [*Dihedral ‘star’ tensegrity structures*](https://doi.org/10.1016/j.ijsolstr.2009.05.018), *International Journal of Solids and Structures* 47(1) (2010), 1–9. In [§5, p. 14 of the author preprint](https://www3.eng.cam.ac.uk/~sdg/preprint/Star.pdf#page=14) they write

> we conjecture that all indivisible dihedral star tensegrity are prestress stable if the height/radius ratio is large enough

We could not read the journal version, because the publisher's site refused access. **Quotations, sections, equations and pages follow the author preprint of 10 September 2008, and the journal numbering was not checked.**

"Prestress stable" is meant as in §4.3, equation (36), of the preprint. The energy of the tension must be positive on all motions that change no length to first order. The preprint does not say that rigid motions are left out. They must be, or no structure could pass, and its figures agree with this reading.

## Numbers for small stars

The digits of $`h_*`$ below are cut off, not rounded. Exact rational arithmetic certifies each one, so the true value is less than one millionth above the number shown.

| n | v | critical height | simple bound of Theorem 1, rounded up |
|---|---|---|---|
| 4 | 1 | 0.455089 | 0.841 |
| 5 | 1 | 0.641980 | 1.056 |
| 6 | 1 | 0.866025 | 1.225 |
| 7 | 1 | 1.013151 | 1.368 |
| 7 | 2 | 0.310621 | 0.706 |
| 8 | 1 | 1.173409 | 1.494 |
| 8 | 3 | 0.109845 | 0.399 |
| 9 | 1 | 1.294659 | 1.607 |
| 9 | 2 | 0.560261 | 0.956 |
| 10 | 1 | 1.422161 | 1.711 |
| 10 | 3 | 0.285586 | 0.654 |

The other indivisible stars with $`n\le10`$ are (3, 1), (5, 2), (7, 3) and (9, 4), and their critical height is 0.

The authors published numerical thresholds for these same stars first, in Table 1 of their paper. Each of their 11 numbers is the exact value rounded up to two decimals, for example 0.46 for (4, 1) and 0.32 for (7, 2).

## Why it works

The balance of forces fixes the force in every cable and strut up to one common factor. It also turns the inequalities "cables do not lengthen, struts do not shorten" into equalities. After removing rigid motions, both centres have no horizontal speed, so every ring point moves only along its circle and up or down. The energy of the tension then is

```math
\Big(s-\frac{c^2}{h^2}\Big)S+\Big(s+\frac{c^2}{h^2}\Big)C+2sP ,
```

where $`S`$, $`C`$ and $`P`$ are sums of squares. If $`h>c/\sqrt s`$, all three factors are positive, and Theorem 1 follows. For Theorem 2 the motion is split into waves around the ring. Each wave gives a 2 by 2 matrix, and one wave is always the first to fail. The formula is the height at which that happens.

## What Lean proves and what it does not

Lean 4 with Mathlib checks **Theorem 1 for every size**, as the theorem `Star.tall`. For explicit coordinates, every motion that respects the cable and strut inequalities and is not rigid has positive energy when $`h>c/\sqrt s`$. A second theorem, `Star.balance`, says that the tensions are in equilibrium. Only the standard axioms `propext`, `Classical.choice` and `Quot.sound` are used.

These parts are **not** in Lean:

* **The match with the paper's node labels, coordinates and definition of prestress stability is not formalised.** The Lean theorem numbers the nodes along the circuit of struts and crossing cables. The match is argued in the proof and in [lean/faithfulness.md](lean/faithfulness.md).
* Theorem 2, which includes the formula for $`h_*`$ and the failure at and below it.
* The uniqueness of the tensions, the dependence on $`n`$ and $`v`$, and the behaviour for large $`n`$.
* The table above, which a separate exact program checks.

## How it was checked

* An AI referee went through the proof line by line and found no error. The [report](audit-opus/AUDIT.md) lists what was and was not checked.
* The referee also built the structures from the preprint's own coordinates and computed the tensions and the energy numerically, without our formulas. For all 244 indivisible stars with $`3\le n\le40`$ the results agree with Theorem 2. In the 225 cases with $`h_*>0`$ the critical height agrees to about $`3\cdot10^{-13}`$.
* The program for the table is tested with 52 damaged tables, and it must reject all of them. An earlier version of this test did not try numbers that are too small, and so missed one of the checks. The referee found this gap, and it is closed.

## Credit

* **The structures, their tensions, the condition for being indivisible, the stability test and the conjecture** are from the paper above.
* **The case $`n`$ odd, $`v=(n-1)/2`$ was already proved by the authors** (§4.2, equation (35)), in a stronger form called super stability.
* **Numerical thresholds were already published**, in their Table 1 and, for four struts, in a [2011 paper](https://www3.eng.cam.ac.uk/~sdg/preprint/multi-stable-star.pdf#page=3), which reads 0.5 from a plot. The exact value there is 0.455.
* **What is new here**, as far as we could find: a proof for all remaining indivisible stars, a simple explicit height that is enough, the exact critical height with the failure at and below it, and the way it depends on $`n`$ and $`v`$.
* The simple bound and the choice of reference frame were first proposed, without proof, in an AI-generated preliminary note for this project.

Our search for earlier answers was limited, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## An extension by the referee

The authors also discuss a star with one more member, which joins the two centres. The referee added an exact criterion for it, in [audit-opus/EXTENSION.md](audit-opus/EXTENSION.md). If the distance of the centres from their rings is kept fixed, these stars also become prestress stable once they are tall enough. If that distance grows in proportion to the height, this can fail. The criterion has since been derived again and refereed on a [later page](../tensegrity-star-height-ranges/README.md), which also shows that there are at most three separate ranges of stable heights.

## Limits

* The result is about ideal structures with point joints, in the exact symmetric shape and without loads. It is a statement about small motions. It gives no strength, no safe load and no margin for a real structure.
* This page treats only first and second order. A [later page](../tensegrity-star-height-ranges/README.md) shows that at every positive height up to $`h_*`$ the star has a finite motion.
* Prestress stability is weaker than super stability. A star that passes the test here can still have other stable shapes with the same members.
* The main theorem is for the star without a member between the centres.

## Running the checks

From this folder, run `bash verify.sh`. The Python programs need only the standard library of Python 3. The Lean step needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | The table of critical heights for $`3\le n\le10`$, in exact rational arithmetic. |
| `python3 checks/mutate.py` | That 52 damaged tables are rejected. The damage shifts root hints, moves each threshold up and down, removes a pair and reverses the order of the roots. |
| `python3 checks/propose.py` | Writes the table file again, in floating point. Its output is not trusted, only compared. |
| `bash lean/run.sh lean/Star.lean` | Compiles the Lean file and prints the axioms used. |
| `bash verify.sh examples` | The three Python steps. |
| `bash verify.sh lean` | The Lean step, with a search for unproved gaps and a check of the axioms. |
| `bash verify.sh` | All of the above. |

The referee's programs in `audit-opus/` are not part of `verify.sh`. They need numpy and scipy. `frameworks.py` compares the formula with full numerical structures and takes about two minutes for $`n\le24`$. `centre.py` and `centre2.py` test the extension in under a minute. Their output is in the two `.txt` files. `label_bridge.lean` can be compiled with `bash lean/run.sh audit-opus/label_bridge.lean`.
