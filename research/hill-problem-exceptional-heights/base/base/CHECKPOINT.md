# Checkpoint, 21 December 2026 (Denver)

**DONE.** No checkpoint was present on entry. The whole
[TARGET.md](TARGET.md) success rule is satisfied under its explicit
companion exclusion. See [README.md](README.md), the [paper proof](proof.md),
prior-work screen (unpublished note), [Lean coverage](FORMAL.md) and
[verification log](verification.log). The supplied base tree was used
read-only. All new work is in this directory.

## Current state

* The preliminary screen found no existing solution of the general
  target. The OpenAlex reverse query gave HTTP 429. Individual work
  lookups confirmed the 20 candidate records from the supplied searches
  as citing the paper. This is a limited screen.
* The two ODE integrations, two interpolation checks and all eight
  slope bounds passed. Symplectic orthogonality identifies the plus
  line slope of one index with the minus line slope of the other.
  Both spectral planes project isomorphically to the regularized
  position coordinates on both sections.
* One moving endpoint basis gives a sine for odd denominators and a
  cosine for both even classes. The branch, reflection and primitive
  multiplier arguments apply to both rotations anywhere in the band,
  including limiting heights at the endpoints. The proof checks all
  near-collision passages, normal velocities, distinctness and least
  physical periods. Scaling horizontal positions by inverse amplitude
  gives a triangle at apex height and a fourth point at the origin.
  For odd denominators the other coordinate reflection fails even on
  the position trace.
* Every denominator from 511 through 7,999,999 passes two independent
  checks. The shorter proof uses direct rational witnesses through
  4850 and seven rows of offsets thereafter. The infinite tail uses
  curvature and inclusion–exclusion. At 510 all five candidates fail
  coprimality. See §8.
* The [full runner](run.sh) completed with exit code zero and
  `PASS all` under the four-core, 8 GB scope. The new Lean files
  cover the endpoint calculation, the simple-zero and analytic
  implicit-function arguments, discrete parity and closure, triangle
  area and the infinite tail from derivative assumptions. All printed
  dependencies use subsets of `propext`, `Classical.choice` and
  `Quot.sound`. This remains a paper proof with certified computation
  and partial Lean verification.

## What failed or needed care

* A gap-two pair is unavailable for 49 denominators in the scan.
  At 530, for example, 67 is the only reduced candidate. Strict
  Taylor enclosures settle all 49. The independent proof only uses
  gap-two pairs after the window is wide enough for the offset rows.
* The same-section quarter-iterate calculation alone misses the two
  rows with unlike endpoints. The extra phase sign at C and the
  backward transfer identity (9) lead to the endpoint bases in §5.
  Using the moving bases avoids checking a particular matrix entry
  of a high iterate.
* Reflection alone gives a period, with possible shorter repeats.
  The nonzero derivative of every shorter return difference excludes
  those repeats. The half turn argument for nonplanarity cannot be
  used for odd denominators. The rescaled triangle works in all rows.
* With both shooting factors zero the linearized defect has rank zero.
  The divided equation then lacks the invertible derivative used here.
  No absence or existence of simultaneous resonances is inferred.
  The excluded even-integral companion for even denominators is
  distinguished from the rank-zero case in §5.

## Proximity and next steps

No mathematical step of the requested local result remains. The full
proof has not undergone external review. For a fresh audit, replay
the command in [README.md](README.md), compare the phase conventions
in §§2–3 with (9)–(10), and check the interpolation remainders against
[base §8](base/proof.md). For further formalization, the missing
bridge is the KS flow and analytic division supplying the hypotheses
of `HillShooting.branch`, along with verification of the interval code.
The separate mathematical problem at a rank-zero resonance would
require studying higher terms of the two-component defect. See
[CONJECTURES.md](CONJECTURES.md) for the evidence and limits.
