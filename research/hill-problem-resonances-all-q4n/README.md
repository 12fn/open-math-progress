# Spatial Hill resonances near one eighth

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run extending an earlier refereed case, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session with its own code: its own integration and its own count to q = 10⁶ agree with every certified range. Not checked by any human.

**What is new, and prior work (21 December 2026).** This extends our [single q = 8 case](../hill-problem-q8-collision-orbit-branches/README.md) of the [Aydin–Batkhin conjecture (arXiv:2410.21245)](https://arxiv.org/abs/2410.21245) to an **infinite family**. On rotation numbers in (0.12, 0.13), every multiple of four q ≥ 396 has a resonance p/q from which two certified analytic branches of spatial orbits issue. The cutoff is sharp for this interval. The conjecture and its numerical evidence are Aydin and Batkhin's, and we found no earlier rigorous infinite-family result. **Scope:** this is not the conjecture for every p/q, and it gives neither a global continuation nor stability.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md) found the uniform-in-q step is exact algebra on q-independent bounds certified over the whole height interval. It recounted the number theory to q = 10⁶ (36 exceptional q, worst margin 0.036 at q = 616). Its own Kustaanheimo–Stiefel model reproduces the certified quantities, and its nonlinear shooting found the branches at q = 400 and q = 1000. The regularization layer near collision is a paper proof carried over from the refereed base case. Lean covers abstract lemmas only. Unpublished.

**Proved by computer-assisted proof.** The open rotation interval
$$
 I=(3/25,13/100)=(.12,.13)
$$
works for **every multiple of four $q\ge396$**. The cutoff is sharp
for this interval. At $q=392$ the only candidate numerators are
48, 49 and 50, and none is coprime to 392.

## The result

For each such $q$ there is a reduced $p/q\in I$ with a unique
crossing of the smaller index $\sigma=\cos(2\pi p/q)$ in the
certified height interval $[.4145,.4355]$ of the upper vertical
collision orbit. Write $h_*$ for that height and $T(h_*)$ for
the primitive vertical period.

Two distinct real analytic branches in regularized sections issue
from the $q$-fold traversal. For every sufficiently small nonzero
amplitude the physical orbits are collision-free and contained in
no affine plane. Their **least** periods tend to $qT(h_*)$. They
cross $y=0$ and $x=0$ orthogonally with nonzero velocities a quarter
of the least period apart. Both positions tend to $(0,0,h_*)$ on
one branch and both tend to the origin on the other. Changing the
sign of amplitude gives a half-period shift on the same orbit.

This proves the [target](TARGET.md) using the geometric $\rho_1,\rho_3$
in the paragraph before [Aydin and Batkhin's conjecture, §2.4.2](https://arxiv.org/pdf/2410.21245#page=12).
The printed $\rho_2$ has fixed points only at $z=0$ and cannot give
the apex limit. PRIOR.md (unpublished note) records the search and its limits.
The analytic construction builds on the supplied
[eighth-cover proof](base/proof.md).

## How the denominators enter

The [proof](proof.md) actually works at every reduced fraction in $I$
with $4\mid q$ and $qY(p/q)\notin\mathbb Z$, where $Y$ is the
second rotation number as a function of the first. The certificate gives
$$
 .239<Y'<.279,\qquad -3.6<Y''<-2.8.
$$
The curvature bound limits the number of possible exceptions to
$2\lceil q^{2/3}/100\rceil$ even before restricting to reduced
fractions. Thus the proportion covered among reduced numerators tends
to one. An elementary count works for $q\ge10^6$. A finite integer
check covers the 249901 remaining multiples from 396 through 999996.

The quarter-period shooting derivative has Chebyshev factors of order
$n=q/4$. Division by amplitude gives an analytic implicit equation
with invertible Jacobian at every selected height. An injective
projection clears every collision passage. Primitivity of the
resonant multiplier excludes every shorter return, including possible
odd reductions left by the half shift.

## Reproduction

Run from this directory with Python 3.12.3, Lean 4.33.1 and the
prebuilt Mathlib environment. No network, Python packages or edits
to the base project are needed.

~~~sh
FC="$HOME/lean/formal-conjectures" systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash run.sh
~~~

The full [runner](run.sh) ends with **PASS all**. See the
[verification log](verification.log). The checks run sequentially.
For a shorter proof replay using just the ascending integrator and
the primary interpolation checker, run

~~~sh
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash -ec 'python3 -B samples.py ascending; python3 -B enclose.py; python3 -B count.py'
~~~

* [samples.py](samples.py) verifies the eight transfer matrices and
  their height derivatives in [samples.txt](samples.txt) in either
  direction using the supplied [KS-time](base/verify.py) and
  [half-angle](base/check.py) integrators. The file is untrusted until
  checked. The optional `generate` mode prints fresh candidates from
  the ascending integrator to standard output.
* [enclose.py](enclose.py) bounds the entire height interval by
  Hermite interpolation with Cauchy and Rolle error estimates,
  including two derivatives. [crosscheck.py](crosscheck.py)
  independently reconstructs the interpolation with an exact rational
  matrix inverse and uses a second calculation of the spectral bounds.
  Both rely on the mathematical estimates in §8.
* [count.py](count.py) verifies the finite prefix, and
  [negative.py](negative.py) checks rejection of erroneous data.
* [General.lean](General.lean) and [Counting.lean](Counting.lean)
  formalize selected arguments, including the projected iterate,
  analytic implicit function step, least return and lattice separation.
  [FORMAL.md](FORMAL.md) explains the hypotheses and scope.

## Scope

This is a paper proof with integer interval checks and partial Lean
verification. The numerical argument relies on Python integer,
rational and integer-square-root semantics. The full theorem has
not had external review or end-to-end formal verification. Amplitude
neighborhoods can depend on the crossing. The result leaves open
exceptional numerators, other regions of the vertical family, global
continuation and stability. See [CONJECTURES.md](CONJECTURES.md).

**Replay note.** The Lean step needs Lean on PATH: run `export PATH=$HOME/.elan/bin:$PATH` before the replay command.
