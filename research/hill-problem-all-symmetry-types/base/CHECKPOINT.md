# Checkpoint, 20 December 2026 (Denver)

**DONE.** There was no checkpoint on entry. The [target](TARGET.md)
is proved, including the quantifier for every sufficiently large
multiple of four. The result uses the geometric vertical-plane
reversers. The certified interval is $(.12,.13)$ with sharp cutoff
$q=396$ for this interval. See [README.md](README.md) for scope,
reproduction and limitations, [proof.md](proof.md) for the full
argument and PRIOR.md (unpublished note) for the initial search. The base
directory was left untouched.

## Current state

* Two integrations checked the same eight transfer and height-derivative
  samples. A degree-15 Hermite interpolant with Cauchy and Rolle
  remainder bounds gives uniform estimates through two derivatives on
  $[.4145,.4355]$. The second implementation uses exact rational matrix
  inversion, dyadic boxes and implicit spectral derivatives.
* The resulting curvature bound excludes three simultaneous integer
  points on any width-$`q^{1/3}`$ segment of the scaled graph. Together
  with the reduced count this handles $q\ge10^6$, with exceptional
  proportion $O(q^{-1/6})$. For the 249901 smaller multiples from 396
  onwards, coprime pairs handle 249865 and center Taylor bounds handle 36.
* Chebyshev projection and divided shooting on the two sections produce
  the two branches. The resonant position projection clears all passes.
  A primitive multiplier excludes every shorter return by the first
  variation of the corresponding difference. See §§6–7 for the time
  integral, the two limits, nonzero velocities and distinctness.
* The full [run.sh](run.sh) replay passed under the 8 GB and four-core
  limits. [verification.log](verification.log) includes the strict tests,
  negative controls and Lean axiom reports. [FORMAL.md](FORMAL.md)
  describes the partial formalization. No numerical amplitude radius is
  claimed or required.

## What failed or needed revision

* The supplied whole-interval integration widened too quickly with
  height. Even a half-width of .0001 at the exploratory center gave a
  slope enclosure extending below .2. The interpolation certificate
  avoids that dependence and also permits a rigorous curvature estimate.
* The half-turn identity by itself could allow an odd reduction of the
  period for general $n$. The primitive multiplier argument is essential
  to the proof as written.
* A pair $p,p+2$ need not be available close to the cutoff. The center
  Taylor enclosure covers precisely the cases missed by that search.
* The independent calculation via trace and determinant gave excessive
  interval widths on 1680 cells and then on the unsplit center bracket.
  Subdivision to 16800 cells and ten pieces of the center bracket
  resolved both. No numeric test was relaxed.

## Next steps and proximity

All parts of this target are complete. There is no outstanding
mathematical step for the stated success rule. For a fresh audit, replay
the commands in README.md and compare the two implementations against
§8, especially the interpolation remainders and the event-time derivative.
This is a paper proof with certified computation and selected Lean
lemmas, without external refereeing of the generalization. For a wider
project the next question would be simultaneous resonances where both
projected factors vanish. The count here bounds their possible number,
and the rank-one shooting argument does not settle that case. The
evidence and limits are in [CONJECTURES.md](CONJECTURES.md).
