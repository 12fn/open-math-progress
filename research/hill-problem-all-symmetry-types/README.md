# Local Hill symmetry types

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own regularized model and shooting, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: the proof read, its own nonlinear shooting at seven resonances giving all 14 orbits with the stated end types and period fractions, its own denominator count to 8·10⁶, and all Python and Lean checks passing. Not checked by any human.

**Scope, prior work and verification (21 December 2026).** This completes the local picture of the [Aydin–Batkhin conjecture (arXiv:2410.21245)](https://arxiv.org/abs/2410.21245) **inside the certified height band** of our [earlier results](../hill-problem-resonances-all-q4n/README.md): for every reduced resonance p/q in that band, for either principal rotation, the two predicted local branch families exist with the predicted symmetry types for q odd, q ≡ 2 (mod 4) and q ≡ 0 (mod 4). We checked that these types match the conjecture's three clauses, reading its printed ρ1–ρ2 as ρ1–ρ3. **Scope is modest.** The band covers rotations of about 0.119–0.131 and 0.0675–0.0704 only, so the smallest resonances that occur are q = 8 and q = 29. The argument is standard reversible-bifurcation parity applied to the certified data. Branches and symmetries were known numerically, but we found no prior proof at any resonance with q > 2. An independent [Opus referee](audit-opus/AUDIT.md) checked all 72 crossings with q ≤ 130 (none degenerate), and its own shooting matched the predicted types and timings at 3/25, 13/101, 2/29, 7/54, 7/102 and 3/44. The regularization layer near collision is a paper proof. Unpublished.

**Proved by a paper argument with certified computation.** For either
principal rotation on $[.4145,.4355]$, every reduced resonance $p/q$,
$q>2$, with the other rotation times $q$ nonintegral has the following
two distinct analytic local families.

| $q$ | A | B | Time between hits |
|---|---|---|---|
| odd | P1 → C1 | P3 → C3 | half the least period |
| $2\bmod4$ | P1 → C3 | P3 → C1 | a quarter |
| $0\bmod4$ | P1 → P3 | C1 → C3 | a quarter |

P and C give limits at the positive apex and at collision, respectively.
1 and 3 give orthogonal crossings of $y=0$ and $x=0$ with nonzero
velocities. All sufficiently small nonzero amplitudes give collision-free
orbits in no affine plane. Least physical periods tend to $qT(h_*)$.
Odd branches lack the other vertical reflection. Analyticity at amplitude
zero is in regularized sections.

**Every integer $q\ge511$ occurs** with a reduced first rotation in
$(.12,.13)$ satisfying the companion test. At 510 there is no reduced
candidate in this interval. Among reduced numerators in the interval
the possible exceptional fraction is $O(q^{-1/6})$ through all integers.

See [proof.md](proof.md) for the theorem and proof. Section 4 uses
symplectic orthogonality to exchange the two eigenline slopes. Section 5
expresses all shooting conditions in moving endpoint bases. Sections
6–7 prove closure, clearance, minimality, geometry and distinctness.
Section 8 proves the cutoff and §9 documents the computational proof.
The numerical inputs are revalidated from the supplied [base](base/proof.md).
The prior-work screen (unpublished note) found no settlement and makes no
priority claim.

## Reproduction

From this directory run the sequential replay with Python 3.12,
Lean 4.33.1 and the supplied prebuilt Mathlib environment.

~~~sh
FC="$HOME/lean/formal-conjectures" systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash run.sh
~~~

The [log](verification.log) ends with `PASS all`. Use `bash checks.sh`
in place of `bash run.sh` for just the Python checks. No installation
or network is needed.

* Two ODE integrations verify the same eight samples. Two interpolation
  methods check the rotation estimates. [directions.py](directions.py)
  checks all eight slopes directly. The proof depends on integer interval
  arithmetic and the analytic error bounds in [base §8](base/proof.md).
* [denominators.py](denominators.py) checks all 7,999,489 denominators
  from 511 through 7,999,999. [prefix.py](prefix.py) independently
  proves that range using rational witnesses through 4850 and seven
  rows of offsets thereafter.
* [Lean coverage](FORMAL.md) includes the endpoint basis calculation,
  simple zeros, analytic implicit function argument, closure, least
  return, odd obstruction and the [infinite tail](Tail.lean) from
  the graph derivative hypotheses. The physical reduction and the
  connection to the numerical estimates are on paper.

## Scope

This is the local geometric version of [Aydin and Batkhin §2.4.2](https://arxiv.org/pdf/2410.21245#page=12)
using the vertical planes in the preceding paragraph. The printed
$\rho_2$ cannot fix an apex. The neighborhoods may depend on the
resonance. Simultaneous resonances, other heights, low covers outside
the hypotheses, global continuation and stability remain outside the
claim. No external refereeing or complete formalization of this
generalization is claimed.

## Failed shortcuts and open cases

A two-numerator test with gap two fails to supply a pair at 49
denominators in the finite range. Taylor bounds cover them.
A half-period shift alone leaves open odd reductions of the period.
The primitive multiplier argument excludes every shorter return.
If both projected factors vanish, the shooting differential loses
both directions. The present proof gives no nonlinear conclusion
there. [CONJECTURES.md](CONJECTURES.md) separates the proven patterns
from the broader conjecture.
