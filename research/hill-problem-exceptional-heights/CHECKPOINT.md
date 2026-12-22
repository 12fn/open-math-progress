# Completed checkpoint, 21 December 2026

**DONE.** This directory started with [TARGET.md](TARGET.md) and
[base](base/), without an earlier local checkpoint. The [prior-work
screen](PRIOR.md) found no settlement. The [result](README.md)
and [proof](proof.md) now cover the entire positive axis. All
required success criteria are met. No finite cutoff remains open.

## State and replay

There are 23 distinct events, all with width-$`10^{-8}`$ isolators.
Counting each vanishing test separately gives 31 simple zeros.
Two real elliptic indices collide near 1.31808046. Real indices
reappear near 2.92766909 above 87. Neither ever returns to the
elliptic interval. The fold of the larger-index rotation is near
0.58672267 and the true inflection near 0.71900865.

* [transfer.cpp](transfer.cpp) with [nodes.py](nodes.py) computed all
  1,546 sample enclosures in [data](data/) using integer balls.
  [models.py](models.py) and [diagram.py](diagram.py) build polynomial
  enclosures, [isolate.py](isolate.py) subdivides, [tail.py](tail.py)
  certifies the unbounded part and [verify.py](verify.py) checks
  consistency including the Markdown sign table.
* The final [isolation](verification.log), [cross-checks](crosscheck.log)
  and [seven Lean identities](lean.log) passed. The sampler was run
  in batches, including a replacement batch for the final tail fit.
  The final schedule stores the very same rational nodes validated
  against the data files. The short replay reads those files.
  The complete replay regenerates them. Commands are in README.md.
* [CONJECTURES.md](CONJECTURES.md) separates proved observations,
  the disproved permanent-nonreal picture and questions outside the
  target. [ESCALATION.md](ESCALATION.md) records DONE.

## Methods tried and corrections

* A floating-point scan suggested the second collision and positive
  asymptotic indices. No finite sampling could rule out later re-entry.
  An early integrator trial anchored a descending step at the lower
  endpoint and disagreed with the large-height limit. It was corrected
  to start at the upper endpoint before generating any retained data.
* The direct symmetric quotient is singular at a fold. Factoring
  the polynomial numerator gives a bracket factor proportional to
  the rotation determinant even through a stationary index. The
  order check at zero caught a preliminary power count for the
  odd and bracket factors. Their orders are 8 and 15.
* Simple leading growth does not certify the tail speed difference.
  The successful argument removes the two integer exponents, uses
  an absolutely convergent change of frame and estimates a function
  of $w$ and $w\log(1/w)$. A trial fit at $w=2^{-20}$ through
  $2^{-34}$ gave loose higher coefficients. The final fit uses
  $2^{-45}$ through $2^{-54}$ with degree three and 192 integration
  orders. A trial bidisk majorant of $10^9$ left the sign of the last
  bracket undecided. The explicit outer and frame bounds justify
  $10^8$, with a strict margin for every test.
* The cross-checks include the previous band data, all sample
  symplectic identities, interval joins and exact leading tail terms.

## Next steps and estimate

No additional mathematical step is needed for this target. The result
is a computer-assisted proof, pending external scrutiny. A referee
can regenerate the samples with the full replay and audit the polynomial
remainder accounting and collision-layer frame against proof.md. The
ODE bounds and global theorem have no end-to-end Lean formalization.
An optional further research direction is the nonlinear crossing
velocity at event 2. It does not affect the exceptional set. The
companion-resonance exclusion remains separate as requested.

Work ended on meeting the full success rule, well within the time
budget. The supplied base was used read-only.
