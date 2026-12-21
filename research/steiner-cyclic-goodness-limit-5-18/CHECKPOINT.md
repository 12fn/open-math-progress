# Session 1 complete, 20 December 2026

**DONE.** No mathematical or verification work remains for the stated
success rule or for the full limit in Question 5. Read
[README.md](README.md) for the exact scope, files and check commands.

## State

* The quick search found no matching resolution. See
  [PRIOR_WORK.md](PRIOR_WORK.md) for coverage and limitations.
* The supplied weight and starter proposals work. Sections 1–2 of
  [proof.md](proof.md) prove the arbitrary-system upper bound and
  equality on the requested progression. Section 3 gives systems
  within two of the upper bound at all other admissible orders from
  37 onward. The appendix gives the position pairs explicitly.
* [Main.lean](lean/Main.lean) checks the theorem, the two extra
  progressions and the epsilon definition of the full limit. All
  eight axiom reports list only the standard three axioms. The
  symbolic certificates, transcription tests and finite checks passed.
  No compiled modules are needed. Checking one source file avoids
  large intermediate module files.

## Search log and unsuccessful approaches

A complete middle interval from the original family does not directly
cover other residues. A missing distance at $v/3$ and changed interval
endpoints need repair. Searching near whole multiples of t with the
original coordinate assignment did not produce a uniform repair.
A trial with four rigid subintervals also missed most residues.
Neither negative search implies nonexistence. Allowing changes near
multiples of $t/2$ and permuting the three coordinates summing to $3t$
gave short substitution lists. Separate even and odd t when necessary.
The 9E pattern has a negative index at t=2 and coincident indices at
t=4. Direct exact cover gives the two listed replacements. The
endpoint search used four nested runs and filled the remaining
positions with two single pairs. See [discovery](discovery/README.md).

## Possible next work

The stated target and the full limit are settled. For a separate
exact-value project, start with the one-step gaps at $r=1$, odd t
at $r=9$, and even t at $r=13$. Evaluate the slack in the pair
inequalities one step below the contradiction, then check whether
integral block counts can absorb it. The upper bound must continue
to allow arbitrary systems, even when the available constructions
have translation symmetry. No general exact formula for these
remaining rows is claimed.
