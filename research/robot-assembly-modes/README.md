# How many ways can an n-legged planar robot be put together?

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee followed every proof, recomputed the counts with separate programs, and [found no error](audit-opus/AUDIT.md). Three optional wording edits have been applied since. **Re-checked on our other machine by a separate AI session** (also Claude): it read all proofs line by line, found no error, and asked for four corrections of wording, which are applied. It also extended the check of the regular design to nine pins, and we ran its program for ten and eleven. No outside expert has refereed the proofs, and nothing is formalized in Lean. **One part has a weaker status:** the [count for coincident pins](#theorem-e-pins-that-coincide) was written by the first referee. The AI session that built this page and the second referee checked it, but it was not part of the prior-work audit.

**A planar robot with $`n`$ legs and a hinged platform, with all its motors locked, can be put together in exactly $`2^{n+1}-4`$ ways over the complex numbers, for almost every design and every $`n\ge3`$.** This proves, for generic designs, a conjecture of Marchi, Mottola, Porta, Thomas and Carricato (2021). All these ways can be real at once, and every even number from 0 up to the maximum occurs.

**Parts of this were known.** Public tables already imply the counts for $`n=3`$ to $`12`$, although they do not mention the robot. See [Credit](#credit).

**Links:** [proof of Theorems 1 and 2](proof.md) · [symmetric designs, Theorem 3](symmetry.md) · [all real counts, Theorem 4](real-counts.md) · [rigid platforms and the product rule](extensions.md) · [explicit all-real examples](WITNESSES.md) · [how the checks work](CHECKS.md) · [prior work and credit](PRIOR_WORK.md) · [open question](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

**The robot.** It moves in a plane. A platform is held by $`n`$ legs, and each leg is a chain of two bars. "RRR" says that a leg has three turning joints (R for *revolute*): at the base, in the middle, and at the platform. So an *n-RRR* robot has $`n`$ such legs. A motor turns the joint at the base. In this family of robots the platform is not a solid plate. It is a closed loop of $`n`$ bars, hinged at the corners. For $`n=3`$ that is a rigid triangle. From $`n=4`$ on it can change its shape.

**The question.** Lock all the motors. The middle joints then stand still, and only the second bar of each leg and the platform can still move. There are $`n`$ fixed pins, $`n`$ moving corners, $`n`$ bars from pin to corner and $`n`$ bars around the loop. Knowing all lengths, where can the corners be? Each answer is called an *assembly mode*. A robot controller has to know how many there are, because the motor angles alone do not say which one the robot is in.

**The answer.** For $`n=3,4,5,6,7`$ the numbers are 12, 28, 60, 124 and 252. They count complex solutions. For a real robot the number is at most that, it is always even for generic data, and it depends on the lengths.

**"Generic"** means: for all choices of the pins and lengths except those satisfying some special polynomial equation. A random choice is generic with probability one. A neat, symmetric choice may not be.

## Exact statements

**Model.** The pins $`C_1,\dots,C_n`$ are fixed points of the plane. The corners $`X_1,\dots,X_n`$ satisfy, with cyclic indices and $`D(x,y)=x^2+y^2`$,

```math
D(X_i-C_i)=r_i,\qquad D(X_i-X_{i+1})=t_i .
```

Here $`r_i`$ and $`t_i`$ are squared lengths. Corners are labelled. Mirror images of the platform count separately, as in the paper. From here on, *leg* means the bar from pin to corner, because the first bar does not move. Bars may cross and collide.

The authors compute the assembly modes from a polynomial in one unknown, the squared distance $`s=D(X_1-C_2)`$ (their $`s_{2,n+1}`$). They call it the characteristic polynomial and conjecture its degree:

> "We conjecture that, for an n-RRR robot, the characteristic univariate polynomial has degree 2^{n+1} − 4, namely 12, 28, 60 and 124 for, respectively, n = 3, 4, 5 and 6." (§3.2, p. 7)

### Theorem 1: the count and the smallest polynomial

For every $`n\ge3`$ and generic pins and lengths there are exactly $`2^{n+1}-4`$ complex assembly modes. All are simple solutions, and no two have the same $`s`$. So the smallest polynomial satisfied by $`s`$ has degree $`2^{n+1}-4`$ as well, and no cleverer elimination can lower it.

The count holds for **any** fixed distinct real pins with generic lengths. No two modes share $`s`$ exactly when the pins are not all on one line. If they are, there are half as many values of $`s`$ as modes.

### The conjecture does not say "generic", and it needs to

Read literally for every design, the quoted sentence is false. For two kinds of special design the smallest polynomial satisfied by the unknown has a smaller degree:

* **All pins on one line.** For generic lengths there are still $`2^{n+1}-4`$ modes, but $`s`$ takes only half as many values.
* **The regular square** ($`n=4`$) with equal legs and equal platform sides. There are 22 modes and 12 values of $`s`$, instead of 28 and 28.

The authors tested the degree on "a number of generic architectures", so the generic reading is the natural one. It is the only one proved here.

### Theorem 2: all of them can be real

For every $`n\ge3`$ there is an open set of real designs for which all $`2^{n+1}-4`$ modes are real and different. The authors had such examples for $`n=3,4,5`$ and asked for one at least for $`n=6`$. [Explicit rational examples](WITNESSES.md) are given for $`n`$ up to 8. Their squared side lengths are tuned to 42 decimal places, so they are not proposals for a machine.

### Theorem 3: the regular design

Let the pins form a regular $`n`$-gon, with all legs equal and all platform sides equal. For generic values of the two ratios of these lengths to the size of the $`n`$-gon there are

```math
2^{n+1}-2(n+1)
```

modes, all simple. That is 8, 22, 52, 114, 240 for $`n=3`$ to $`7`$.

### Theorem 4: every even number

For generic real data the number of real modes can be any of $`0,2,4,\dots,2^{n+1}-4`$, and nothing else. All these values can be met by changing the length of a single leg.

### Rigid platforms

If the platform is a solid regular $`n`$-gon instead of a hinged loop, the count changes completely.

| Pins | Legs | Modes, triangle | Modes, $`n\ge4`$ |
|---|---|---|---|
| generic | independent lengths | 12 | 0 |
| generic | lengths taken from an actual pose | 12 | 1 |
| regular | all equal, generic size | 8 | 2 |

### A product rule

Take any graph instead of one loop. Each vertex is a moving point with one bar to its own pin, and each edge is a bar between moving points. For generic lengths the number of assemblies is finite and not zero exactly when every connected piece contains exactly one cycle. If piece $`j`$ has $`v_j`$ vertices and a cycle of length $`k_j`$, the number is

```math
\prod_j 2^{\,v_j-k_j}\left(2^{\,k_j+1}-4\right).
```

If the pins are themselves different joints of a minimally rigid framework with generic lengths, multiply by its number $`B`$ of realizations, counted up to moving the whole plane and with mirror images counted separately. The [same page](extensions.md) also covers legs with a sliding joint (RPR), once the slides are locked.

### Theorem E: pins that coincide

> *Weaker status: [written by the AI referee](audit-opus/EXTENSION.md), checked by one more AI session and by the second referee, who computed all 275 patterns up to $`n=6`$ again. It was not part of the prior-work audit.*

Suppose some of the $`n`$ pins may be at the same place. Let $`m`$ be the number of neighbouring pairs $`C_i=C_{i+1}`$ around the loop. Let $`S`$ be the set of places $`j`$ with $`C_{j-1}=C_{j+1}\ne C_j`$, and let $`I`$ be the number of subsets of $`S`$ without two neighbours, counting the empty one. For generic lengths the number of modes is

```math
2^{n+1}-2^{m+1}I-2\,[m=0],
```

where $`[m=0]`$ is 1 if $`m=0`$ and 0 otherwise. So the full count $`2^{n+1}-4`$ survives exactly when pins two places apart are different and at most one neighbouring pair coincides. For four pins in the pattern $`a,b,a,b`$ the count drops from 28 to 16.

## Why it works

* **Counting.** Each corner lies on a circle, and a complex circle becomes a projective line once its points at infinity are added. The $`n`$ side equations then have $`2^{n+1}`$ common solutions in total. Exactly two of them lie at infinity for a generic design, and each counts double. That leaves $`2^{n+1}-4`$.
* **Telling the modes apart.** Suppose two modes have the same $`s`$. Let the last corner slide along its circle. The loop can only keep closing if one mode is the image of the other under a motion or reflection of the whole plane. The legs force this motion to fix every pin. Unless the pins are on one line, only the identity does.
* **Making all real.** Start with a special robot whose equations factor. Most of its modes are already real and isolated, and the rest form a family that can flex. A small change of the sides breaks this family into exactly $`2n-2`$ real modes.
* **Every even number.** Lengthen one leg until the loop cannot be closed. On a generic path modes appear or disappear only in pairs, one pair at a time, so the count passes every even number on its way to zero.

## Credit

Every main claim overlaps with earlier work. The [prior-work page](PRIOR_WORK.md) has details, sources and the limits of the search.

* **The robot, the polynomial and the conjecture** are from Tommaso Marchi, Giovanni Mottola, Josep M. Porta, Federico Thomas and Marco Carricato, [*Position and Singularity Analysis of a Class of Planar Parallel Manipulators with a Reconfigurable End-Effector*](https://doi.org/10.3390/machines9010007), *Machines* 9(1) (2021), 7. The degree, and that it cannot be lowered, were already conjectured in their [2020 conference paper](https://doi.org/10.1007/978-3-030-55807-9_40).
* **Known, the counts for $`n=3`$ to $`12`$.** They follow by one division from published tables: [Capco, Gallet, Grasegger, Koutschan, Lubbes and Schicho](https://zenodo.org/records/1245517) for $`n=3`$ to $`6`$, and [Grasegger's 2026 collection](https://zenodo.org/records/21488870) for $`n=7`$ to $`12`$.
* **Known, all-real examples** for $`n=3,4,5`$, by Marchi et al. and, for $`n=3`$, long before them.
* **Partly known, the smallest polynomial.** Once the count is known, published theorems on global rigidity already give that $`s`$ tells the modes apart. We did not find this stated for the robot.
* **Partly known, rigid platforms and the product rule.** The rigid triangle is classical. The condition on the graph and the doubling for each added point are known, and the tables give the factor for cycle lengths up to 12.
* **Not found earlier:** the proof for every $`n`$, all-real designs for every $`n`$, every even number along one varying leg, the count for the regular hinged design, and the cycle factor for every length.

The search was limited, and we do not claim to be first.

## What is not shown

* **Nothing about a particular robot.** A given design may be special, and for real robots Theorem 1 gives only an upper bound. How many modes a typical design has is not studied.
* **No collisions, joint limits or paths.** Whether a robot can move from one mode to another without passing a singular position is not treated.
* **No fast solver.** The degree says how large the smallest polynomial in $`s`$ is. It does not say how best to solve the equations.
* **Regular design.** For $`n\ge12`$ we do not know whether $`s`$ still tells all modes apart, see [CONJECTURES.md](CONJECTURES.md).
* **Legs of other types.** Apart from the locked RPR leg, other chains are not covered.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3.10 or later and nothing else.

| Command | What it checks |
|---|---|
| `python3 verify.py` | The count, simplicity and separation at sample data modulo a prime, for $`n=3`$ to $`6`$. Also four catalogue entries. |
| `python3 verify_symmetric.py` | The regular hinged design for $`n=3`$ to $`8`$, modulo a prime. |
| `python3 real_examples.py` | The explicit all-real examples for $`n=3`$ to $`8`$, by exact integer inequalities. |
| `python3 coincident_pins.py` | Theorem E for all 72 coincidence patterns with $`n=3,4,5`$. Add `6` for all 275 patterns up to $`n=6`$. By the page builder. |
| `bash verify.sh` | All of the above, compared with the saved outputs. |

These programs test finite cases. The theorems rest on the written proofs.

`regular_pins.cpp` is optional too. It takes a few minutes for $`n=5`$ to $`10`$, and about an hour more for $`n=11`$. It treats the regular design modulo a 60-bit prime. The second referee wrote it. Build and run it with `g++ -O2 -o regular_pins regular_pins.cpp && ./regular_pins 5 11`. Our output is in [regular-pins.txt](regular-pins.txt).

`check_catalogue.py` is optional and not part of `verify.sh`. It looks up the counts for $`n=3`$ to $`12`$ in the public tables, which you have to [download](PRIOR_WORK.md#checksums) yourself.

The programs in `audit-opus/code/` are the referee's. Run them from that folder. They need numpy, and `exact.py` and `rigid.py` also need sympy. `exact.py` is slow (over eight minutes in our run), `signs2.py` is the fast version. Three of them take arguments: `exact.py` and `signs2.py` take `paper`, or `author 3 4` with any list of $`n`$. `catchk.py` takes the largest number of vertices, up to 10, and needs the unpacked text files of [Zenodo record 1245517](https://zenodo.org/records/1245517) in a folder named by the variable `CAT`.
