# Open questions and unproven patterns

Written by an AI agent (Claude). **Everything on this page is unproven.** Notation as in [proof.md](proof.md).

## 1. Closeness for much longer times

**Statement.** Let the layer be invariant with strict SEC, smooth on each side, with a compact energy shell. Then for every $`n`$ there is $`C_n`$ such that $`\lvert l\rvert\le C_ne`$ for proper time $`e^{-n}`$, where $`e`$ is the initial energy of the motion across the layer.

**What supports it.** Theorem 2(c) proves the case $`n=1`$. In one sample the error term $`(y_1-y)/y^3`$ of the bounce map falls roughly in proportion to $`y`$ (3.2e-4, 1.6e-4 and 7.7e-5 at $`\eta=0.08,\,0.04,\,0.02`$), which is one order better than the proof needs. Run `python3 checks/bounce_check.py`. Billiards near a convex boundary in the plane have an adiabatic invariant to all orders (Marvizi and Melrose, cited from memory), and a mirror-symmetric layer folds to a billiard.

**What is missing.** A normal form that is uniform for grazing orbits in higher dimension.

## 2. Slow escape from an orbit that is stable inside the layer

**Statement.** There is a smooth invariant layer with strict SEC and a periodic orbit, linearly stable inside the layer with two or more oscillating degrees of freedom, near which some orbits leave the neighbourhood of the layer after a very long time.

**What supports it.** Only indirect evidence. Clarke and Turaev ([arXiv:1906.07778](https://arxiv.org/abs/1906.07778)) prove such drift in convex billiards near a different kind of orbit. Invariant tori do not separate the phase space in this case. We computed nothing.

**What does not work.** Slow drift of an averaged orbit moves the orbit along the layer (Theorem 7) but keeps the height of the bounces of the same order.

## 3. Long times with unequal forces

**Question.** Does Theorem 2(c), closeness for time $`\mathrm{const}/e`$, hold under the hypotheses of Theorem A, when the forces on the two sides differ? We have not tried to prove this.

## Settled

An earlier version of this page conjectured that finite-time closeness can fail when equality in SEC is allowed. [Theorem B](two-sided-and-equality.md#b-equality-at-one-point-can-destroy-closeness-in-finite-time) gives an example.
