# DONE

The full success rule in [TARGET.md](TARGET.md) is met by the
[computer-assisted theorem](README.md) and [proof](proof.md).

* All 23 events have pairwise disjoint height intervals of width
  $10^{-8}$. The sign table covers all gaps for all fifteen tests.
  All 31 individual test zeros are simple, with the coincidences
  accounted for by identities.
* Both simple elliptic labels, parabolic and collision endpoints,
  the single fold, the true inflection and the extraneous symmetric
  zeros are distinguished. There is no late elliptic return.
* The unbounded tail follows from an analytic change of frame,
  a bidisk estimate and certified coefficient and derivative bounds.
  It overlaps the finite computation. The [verification](verification.log)
  and [cross-checks](crosscheck.log) passed.
* [Lean 4.33.1](lean.log) verifies seven algebraic identities. The
  complete theorem uses the paper argument and certified integer
  computation. Independent review of that combination remains valuable.

The denominator-dependent companion condition was explicitly separate.
