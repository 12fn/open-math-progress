# Does a thin gravitating layer hold on to the orbits inside it?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Claude) wrote the proofs in [proof.md](proof.md). One fresh AI referee (also Claude) read them, found no wrong theorem and asked for corrections of framing and credit, of one statement about the 2016 paper and of one step in the proof of item 5, which have been made. That referee also wrote the two further theorems in [two-sided-and-equality.md](two-sided-and-equality.md). **Re-checked on our other machine by a separate AI session** (also Claude): it derived all nine items and both further theorems again by hand and found no wrong theorem. It found that the first text defined "close" too narrowly, which has been corrected. It did not check the quotations or the statements about other papers. A separate AI audit looked for earlier work. No human has read any of this. **Lean checks only some linear algebra**, see below.

A very thin layer of matter, such as an idealized galactic disk or a hollow shell, has its own gravity. Some particles orbit inside the layer. Push one of them slightly out of the layer. Does it stay close?

If the layer pulls nearby particles back from both sides, one expects yes. In general relativity pressure also gravitates, so the pull depends on the kind of matter and on the speed of the particle. In 2016 Vieira, Ramos-Caro and Saa conjectured that a standard assumption on matter, the *strong energy condition*, is enough.

**The 2016 conjecture is true in the sense its authors most plausibly meant.** Under the strong energy condition in its strict form, the force next to the layer always points back to it. The argument is short, and its core was known. Beyond that we show how close the orbit stays and for how long, and which hypotheses are needed.

**Links:** [proofs](proof.md) · [unequal sides, and equality at one point](two-sided-and-equality.md) · [prior work](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## The question

The conjecture is on p. 11 of [arXiv:1610.02369v2](https://arxiv.org/abs/1610.02369v2) ([Phys. Rev. D 94, 104016](https://doi.org/10.1103/PhysRevD.94.104016)):

> we conjecture that the strong energy condition for the stress-energy content of a singular timelike hypersurface is a sufficient condition to guarantee "transversal" stablity of the periodic orbits of this hypersurface, provided that this surface is invariant under the timelike geodesic flow.

A "singular timelike hypersurface" is the layer with its history in time. "Transversal" means perpendicular to the layer. (The spelling "stablity" is in the original.)

The conjecture is older than the paper. **It already appears in [Vieira's doctoral thesis](http://repositorio.unicamp.br/handle/REPOSIP/276894)** (UNICAMP, 2015, in Portuguese), p. 102. There it has one more hypothesis: the orbits must be stable for motion within the layer.

Two terms are left open, and the answer depends on them.

* **Stable.** For disks the paper calls an orbit vertically stable when the force just off the disk points back to it. It treats radial stability as a separate condition. The thesis uses the same criterion for general layers in Newtonian gravity (pp. 103–104). This is the sense meant in our answer.
* **Invariant.** Particles that start inside the layer should be able to stay in it without help. The paper does not say more. We use the following definition: the forces on the two sides are exactly opposite. This holds for every layer that is a mirror image of itself, like all disks in the paper. The thesis (pp. 101 and 103) asks for less: the forces on the two sides have opposite signs. In that sense of the word, Theorem A below is the statement that applies, and the answer is again yes.

## A worked example: a hollow shell

Take a thin round shell of radius $`R=5M`$ around empty flat space. $`M`$ is its mass as seen from outside, in units with $`G=c=1`$. A particle runs round the shell with speed $`v`$. Inside there is no gravity, so just inside the shell the particle flies outwards, back to the shell. Just outside, gravity must be strong enough to bend its path back. That fails for fast particles. The limit is $`v^2=M/(R-2M)=1/3`$, about 58% of the speed of light.

| speed | force towards the shell, just inside | force towards the shell, just outside | result |
|---|---|---|---|
| 0.5 | 0.0667 | 0.0172 | stays close for all time |
| 0.6 | 0.1125 | -0.0065 | leaves on the outside (out to about $`23M`$, then falls back) |

(Forces per unit mass, in units of $`1/M`$.) For $`v=0.6`$ the strong energy condition holds. But the outside force has the wrong sign, so the shell is not invariant for this particle, and the conjecture does not apply. The speed limit is a known result of Gleiser and Ramirez (2009).

## Exact statements

$`l`$ is the distance from the layer, with a sign for the side. $`u`$ is the velocity of the particle in spacetime. $`Q`$ is the trace-reversed stress tensor of the layer, $`Q_{ab}=S_{ab}-h_{ab}S/(D-2)`$ in $`D`$ spacetime dimensions, where $`h`$ is the metric of the layer. Put $`a(u)=4\pi Q(u,u)`$. The strong energy condition (SEC) says $`a(u)\ge0`$ for all timelike $`u`$ tangent to the layer. *Strict* means $`a(u)>0`$, and the paper writes it with strict inequalities. "Invariant" means that the two extrinsic curvatures are opposite, $`K^+=-K^-`$.

**Any dimension, no symmetry, invariant layer, and $`a(u)>0`$ along the orbit (which strict SEC guarantees)**

1. *Force.* The acceleration perpendicular to the layer is $`-\mathrm{sgn}(l)\,a(u)+O(l)`$, so it points to the layer. This confirms the conjecture. The force criterion is not new, see [Credit](#credit).
2. *Finite time.* On any fixed time interval, slightly perturbed orbits stay near the layer and near the motion within the layer. If $`a(u)<0`$ at one point of the orbit, this fails.
3. *Long time.* Let $`e`$ be the small energy of the motion across the layer. Then $`\lvert l\rvert=O(e)`$ up to proper time $`\mathrm{const}/e`$, as long as the motion along the layer stays in a compact region where $`a`$ is bounded below.

**All time, invariant layer, $`a(u)>0`$ along the orbit.** Here "close" means close to the orbit as a path, not in step with it, and it allows a shift along the symmetries of the spacetime.

4. *Orbits generated by a symmetry*, such as circular orbits, stay close for ever if they are a strict minimum of the reduced potential within the layer. The disk case is in the 2016 paper, and the thesis treats round shells.
5. *Orbits with one oscillating degree of freedom* within the layer, such as eccentric orbits in a stationary, axially symmetric spacetime, stay close for ever if the data are smooth on each side. This uses Moser's twist theorem.

**Unequal forces.** The next result was written by the first referee and read by two further AI sessions.

* **Theorem A.** The two forces need not be equal. If both sides attract along the orbit, the orbit is still held as described in items 1, 2, 4 and 5, with a different force on each side. We do not claim item 3 in this case. The [exact statement and proof](two-sided-and-equality.md#a-attraction-from-both-sides-is-enough) are on a separate page.

## Why the hypotheses are needed

None of the following contradicts the conjecture. In each case one hypothesis is weakened or more is asked.

6. *Equality in SEC is allowed.* There is a layer in vacuum with $`a(u)=0`$ for only one particle, which is at rest. It is stable within the layer but leaves it exponentially fast.
7. *Stability within the layer is dropped, and closeness is asked for all time.* There is a disk with strict SEC and an unstable circular orbit. Arbitrarily near the orbit there is an open set of starting data, almost all of which end infinitely far above or below the disk. The thesis assumes stability within the layer, and the paper lists it as a separate condition.
8. *Closeness to the orbit is asked, not only to the layer.* On a certain round shell with strict SEC, any small push out of the layer slowly turns the plane of an inclined orbit. The turn reaches a fixed angle in time $`\mathrm{const}/e`$. The orbit does stay near the shell.
9. *Invariance is weakened.* If one only asks that particles can slide along the layer, zero force on one side is allowed, and particles leave on that side. That such a hypothesis is needed was already noted in the thesis.

* **Theorem B** (written by the first referee, read by two further AI sessions). If $`a(u)=0`$ at a single point of the orbit, even item 2 can fail: orbits starting arbitrarily close are a fixed distance away after a fixed time. The example is a flat table with a smooth convex edge. (On this layer, particles that do not move along the edge have $`a(u)=0`$ everywhere, so SEC holds there but is not strict.) A particle bounces infinitely often in a finite time and ends up running along the edge. Run it backwards. Such tables are [not new](two-sided-and-equality.md#credit-for-the-billiard).

## Why it works

Next to the layer the particle moves like a ball bouncing on a floor, with gravity $`a(u)`$ on both sides of the floor. A ball with little energy cannot rise far. As it moves along the layer, $`a(u)`$ changes slowly compared with the bounces. Then $`e^{3/2}/a`$ is nearly constant, and this gives the long time in item 3. With one oscillating degree of freedom, the bounces are described by a map of the plane that preserves area and turns outer circles faster than inner ones. Moser's theorem then gives closed curves that no orbit can cross.

## What Lean proves and what it does not

[lean/LayerAlgebra.lean](lean/LayerAlgebra.lean) checks five facts of linear algebra. Two are about quadratic forms on an open set of vectors, and three translate SEC into conditions on density and pressures, for four spacetime dimensions. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used. **Lean proves nothing about geodesics, layers or stability.** See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* That the strong energy condition makes a thin layer attract nearby free particles was shown for Z2-symmetric thin branes in five dimensions by Seahra and Wesson (Class. Quantum Grav. 20, 1321, 2003; arXiv:gr-qc/0302015, eqs. 38-40); item 1 is the same computation in any dimension and for K+ = -K-. Seahra (Phys. Rev. D 68, 104027, 2003; arXiv:hep-th/0309081) gave the corresponding condition for smooth totally geodesic hypersurfaces.
* The conjecture already appears in R. S. S. Vieira's doctoral thesis (UNICAMP, 2015, sections 4.3 and 4.4), which assumes stability within the layer, proves the force criterion for static round shells and sketches it for general Newtonian layers.
* The speed limit for circular orbits on a static shell, v^2 < M/(R-2M), is the condition L^2 < M R^2/(R-3M) found by Gleiser and Ramirez (Class. Quantum Grav. 26, 045006, 2009; arXiv:0807.4728, section V). The two-sided force identity is Israel's junction condition (Nuovo Cimento B 44, 1, 1966).
* Smooth convex tables whose billiard has infinitely many bounces in finite time are not new: Y. Shmalo (Zenodo, 13 December 2026, doi:10.5281/zenodo.25158485) gave a closely similar construction for cones, and Halpern (Trans. Amer. Math. Soc. 232, 297-305, 1977) gave C^2 planar examples, as described by Mironov and Yin (arXiv:2502.01997). We claim only the use of such a table for a gravitating layer. We have not read Halpern's paper or M. E. Taylor's (Comm. Pure Appl. Math. 29, 1-38, 1976), which may contain a smooth example.
* The criterion for disks, and the nearly constant quantity behind item 3, are in the 2016 paper. It says that the criterion had already been suggested by Bardeen (1970). The method of item 5 is Lazutkin's and Moser's.

**What is ours**, as far as a limited search shows: the error estimates and time scales, item 5, Theorem A in general, the examples in items 6 to 9, and the use of the billiard for a layer. More in [PRIOR_WORK.md](PRIOR_WORK.md).

## What is not known

* Does an orbit that is stable within the layer stay near it for ever when it has two or more oscillating degrees of freedom? Very slow drift may be possible.
* Does the long time in item 3 also hold when the two forces are unequal?
* The example in item 6 covers only a small piece of a layer. The spacetimes in items 8 and 9 are not complete, isolated bodies in vacuum, and in item 8 we did not check the energy conditions of the surrounding matter. Only the stress of the layer enters the conjecture.
* All results are about test particles. They do not say that the layer itself is stable.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 and works without network. With `sympy` and `mpmath` installed it runs everything, otherwise it says what it skips. If these are in another Python, set `PYTHON` to it. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 checks/check_certificates.py checks/certificates.json` | The spacetimes in items 6 to 9, in exact arithmetic (sympy). |
| `python3 checks/mutation_test.py` | That 26 altered versions of that data are rejected. |
| `python3 checks/two_sided.py` | The shell formulas exactly (sympy), and the conserved quantity for unequal forces numerically. Altered statements are rejected. |
| `python3 checks/flat_table.py` | The first five arcs of the table in Theorem B and a closing arc, numerically. Altered data are rejected. |
| `python3 checks/bounce_check.py` | The size of the error terms in item 5 for one sample (mpmath). |
| `bash lean/run.sh` | Compiles the Lean file and prints the axioms. |
| `bash verify.sh` | All of the above. |

Not part of `verify.sh`: `checks/numerics.py` (numpy and scipy, 90 seconds) simulates items 7 and 8, and its output is in `checks/numerics.log`. The numerical programs illustrate the theorems and are not part of any proof.

The programs in `audit-opus/programs/` are the referee's own.
