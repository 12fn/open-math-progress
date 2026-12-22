# Eighth cover of the upper Hill collision orbit

> **Checking status (21 December 2026):** proved locally by computer-assisted proof (interval arithmetic), self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own regularized model, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by an AI agent with its own interval code (crossing Γ = 4.52116822745 ± 1.2·10⁻¹², resonant index 0.70710678119 ± 2.4·10⁻¹⁰, one simple crossing in the interval); the proof was read, not formalised. Not checked by any human.

**Scope, prior work and verification (21 December 2026).** This is **one case** of part 2 of the conjecture of [Aydin and Batkhin (arXiv:2410.21245, CMDA 2025)](https://arxiv.org/abs/2410.21245): the critical orbit with stability index cos(2π/8) (q = 8, k = 4, n = 2) at h ≈ 0.425343, Γ ≈ 4.521168, on the upper Hill vertical collision orbit. A second height, near h ≈ 1.302 (Γ ≈ −0.159), also has a stability index equal to cos(2π/8) and is covered by the conjecture as stated, but it is **not** treated here. The conjecture is not settled in general. Aydin and Batkhin predicted the branches and their symmetries numerically, and noted that the near-origin family "could not be computed by the Lidov's method". **New here is a rigorous local existence proof of both doubly symmetric families,** with the locations conjectured by Aydin and Batkhin, reading their printed ρ1–ρ2 as ρ1–ρ3: one family has both symmetry points near z ≈ a\*, the other has both near the origin, converging to (0,0,h\*) or to the origin as the amplitude tends to zero. Our reading of the symmetry labels follows the paragraph before their conjecture (ρ1–ρ3, ρ3–ρ1). The conjecture itself prints ρ1–ρ2, which is incompatible with the stated geometry. An independent [Opus referee](audit-opus/AUDIT.md) checked the analytic argument line by line and re-derived every interval tail constant: only the regular transverse system is integrated, so the collision singularity is never touched. Its own Kustaanheimo–Stiefel model reproduces the crossing (h\* ≈ 0.4253432181), the indices, the slope, and both nonlinear families with the claimed locations. The Lean part covers abstract lemmas only, and no explicit amplitude range is given. Unpublished.

**Verdict — proved locally, by computer-assisted proof.** This addresses
shortlist item 6 (unpublished note)
for the two vertical symmetry planes. The proof also gives the second,
near-origin family at this same crossing.

## Exact target

Cengiz Aydin and Alexander Batkhin, [arXiv:2410.21245v2, §2.4.2,
conjecture part 2, p. 12](https://arxiv.org/pdf/2410.21245v2#page=12),
[published in CMDA (2025)](https://doi.org/10.1007/s10569-025-10241-7),
give the following location clause in the case $q=4n$.

> the orbits of one family have both points near $`z \approx a^*`$ and the orbits of the other family have both points near the origin.

Here the points are the orthogonal symmetry intersections. The
specialization proved is $p=1,q=8,k=4,n=2$ at the following isolated
crossing of $\mathcal B_0^+$, with $`a^*=h_*`$.

**Notation matters.** The [definitions (6), (7) and (9)](https://arxiv.org/pdf/2410.21245v2#page=7),
Step 5 and the paragraph introducing the conjecture give the two
vertical planes as $\rho_1$ and $\rho_3$. The conjecture prints
$\rho_1$ and $\rho_2$. A literal $\rho_2$ fixed point must have $z=0$,
which precludes convergence of that point to $`z=h_*>0`$. The theorem
uses the geometry. It does not affirm the incompatible subscripts.

## What is proved

For the spatial circular Hill Hamiltonian of that paper, with
$\Gamma=-2H$, the upper vertical collision orbit of maximum height $h$
has exactly one crossing of the index $1/\sqrt2$ in
```math
0.4253432181042\le h\le 0.4253432181044 .
```
At the crossing $`4.5211682274<\Gamma_*<4.5211682275`$,
the other stability index is in $(0.90736,0.90738)$, and the derivative
of the resonant index with respect to $\Gamma$ is in $(0.1994,0.1996)$.

There are two distinct real analytic local branches in regularized
section coordinates. For every sufficiently small nonzero signed
amplitude the physical orbit is collision-free and spatial. Its **least**
period tends to eight times the primitive vertical period. The orbit
crosses $y=0$ and $x=0$ orthogonally with nonzero velocities a quarter
period apart. On one branch both points tend to $`(0,0,h_*)`$. On the
other both tend to $(0,0,0)$. The two signs on one branch differ by a
half-period shift. Reversing the order of the two planes is not the
distinction between the branches.

[The proof](proof.md) derives a regularized return map and reduces the
bifurcation test to a transverse linear transfer and its parameter
derivative. After dividing the shooting equation by amplitude, its
Jacobian is invertible by the simple resonance. The analytic implicit
function theorem gives a continuum of solutions. The position projection
of the resonant plane at the collision section is injective, which
excludes collisions on the punctured branches.

## Reproduction

Run from this directory. No network or third-party Python package is
needed. The proof checks used Python 3.12.3. Each checker can be run
with just its own source and [certificate.txt](certificate.txt).

~~~sh
systemd-run --user --scope -q -p MemoryMax=6G python3 check.py certificate.txt
systemd-run --user --scope -q -p MemoryMax=6G python3 verify.py certificate.txt
systemd-run --user --scope -q -p MemoryMax=6G python3 mutate.py
~~~

* [check.py](check.py) descends in a rational half-angle coordinate,
  differentiates with respect to height and uses Cauchy bounds on
  Taylor tails. Its last line is **PASS (half angle)**.
* [verify.py](verify.py) starts at collision, ascends in KS time and
  differentiates in Jacobi constant. It validates real Taylor remainder
  boxes, isolates the moving apex and tests the characteristic polynomial
  at the endpoints. Its last line is **PASS (ascending, KS time)**.
* [mutate.py](mutate.py) reruns both originals and requires both to
  reject a false transfer derivative and a shortened interval missing
  the root. Each must fail on the corresponding numerical test. All
  six outcomes were verified. See [§7](proof.md#7-verification-of-the-finite-lemma)
  for the certificate format and enclosure proofs.

For optional regeneration, [probe.py](probe.py) uses floating-point
Runge–Kutta shooting and finite differences. It writes certificate.txt,
so use the following isolated replay if desired. Its estimates are
exploratory and are never trusted by either checker.

~~~sh
mkdir -p replay
(cd replay && systemd-run --user --scope -q -p MemoryMax=6G python3 ../probe.py)
cmp certificate.txt replay/certificate.txt
~~~

To recheck the [Lean fragment](lean/Branch.lean) with the supplied
Lean 4.33.1 and Mathlib environment, run

~~~sh
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh
~~~

## Trust and limits

The full result is a paper proof with two independently implemented
integer interval computations. The programs share the derived
mathematical model and certificate, and import no code from one another
or from the probe. They rely on Python integer semantics and integer
square root. This is not external peer review or end-to-end formal
verification. The [Lean mapping](lean/faithfulness.md) identifies the
proved abstract lemmas, including analytic local solvability under the
specified hypotheses, simultaneous clearance and least return count.
Their printed dependencies are limited to propext, Classical.choice
and Quot.sound.

The implicit function theorem gives a local existence neighborhood
without a numerical lower bound on its size. No result on global
continuation, stability of the new orbits, other crossings or the
general denominator conjecture is claimed.

The prior-work audit (unpublished note) found no earlier certification of
this case. It records gaps in citation coverage and credits the
original prediction, the earlier numerical work including Lidov's,
and the fourth and sixth vertical covers already studied by Aydin
and Batkhin.
