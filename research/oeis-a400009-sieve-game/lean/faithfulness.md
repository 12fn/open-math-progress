# Faithfulness and the limit of the formalization

Run `FC=~/lean/formal-conjectures make formal` from the project root.
[run.sh](run.sh) reads the selected checkout's toolchain and imports
the built Mathlib packages without modifying that checkout. The run
used Lean 4.33.1. The source is [Sieve.lean](Sieve.lean).

## Statements and definitions

The numerical problem comes from [OEIS A400009](https://oeis.org/A400009)
and shortlist item 6 (unpublished note). The reference for the
general game is [Fenner and Rogers, arXiv:1505.07416v2](https://arxiv.org/pdf/1505.07416).
All names below are in `Sieve`.

| Source notion | Lean meaning |
| --- | --- |
| OEIS initial position | `board n` is the finite inclusive interval from 2 to n. Thus `board 1` is empty. |
| Poset play in §1.1 | `cut s x` filters by the negation of natural-number divisibility of the remaining label by x. Membership of x in s makes this a legal move. The selected x vanishes. |
| Definitions 2.22–23 | `mex` uses the least missing natural. `sg` uses well-founded recursion on cardinality and takes the mex of the image of all possible choices. Attaching membership proofs to the elements supplies the decrease proof. |
| Uniqueness | `excluded`, `attained`, `determines` are the two mex tests and their converse. `iso` proves invariance under a map preserving and reflecting order. |
| Lemma 2.21 | `cancellation` specializes the fixed-down-set lemma to divisibility. It proves equality of nimbers directly. The mirror move after a nonfixed choice follows from incomparability and produces a smaller invariant board. |
| OEIS isolated prime rule | `toggle` switches adjacent even and odd numbers. `isolated` establishes this switch for adding an incomparable label. `primeSteps` unconditionally proves the three relations for 67, 71 and 73. |

## Connection to the independent replay

* `tag` maps a label to the first prime at least 7 dividing it from the
  displayed list through 73, or 0 if absent. `place` returns the
  cofactor, or the base label itself. `pair_test` checks the divisibility
  rule on every pair in 2..76 by kernel reduction. `decode_place`
  checks the inverse on this interval. This includes 49.
* `Match` describes an involution of tags fixing 0 for which every
  occupied place has its matching place. Exchanging any two identical
  profiles in `check.cpp` meets these conditions. `cancelGroups`
  justifies discarding the moved groups. `Packing` specifies an
  assignment to valid labels preserving places and the base, with no
  collisions between occupied tags. `pack` justifies this relabelling.
  `Reduction.sound` covers compositions and bounds the final size.
* For `Replay`, the domain is intended to be all unions of one base
  subset and one normalized remainder from the checker's two lists.
  The function `norm` leaves the base intact and applies `reduce` to
  the remainder. The intended `lookup` is the byte at those two indices.
  Only domain entries matter. `step` requires every legal move followed
  by normalization to be a valid reduction into the domain. `score`
  requires exactly the mex recurrence there. `Replay.correct` proves
  any such table correct by strong induction on board size.
* `claims` holds the eleven requested rows of the certificate.
  [compare.py](compare.py) compares that literal with
  [openings.txt](../openings.txt). `checkedMex` verifies absence and
  coverage in each list using `decide +kernel`. `labels_eq` identifies
  the list of opening moves, in order, with the board. `Covers` says
  each actual opening can be normalized into the domain and the
  resulting lookups give the listed sequence. `checkedRows` proves the
  values of roots and all openings given these hypotheses.
  `extension` extracts exactly the eleven terms in order.

## Trust boundary

`extension` takes a `Replay` and a proof of `Covers` for it. Neither a
concrete four-billion-cell table nor a kernel proof of its local equations
is supplied. The [paper proof](../proof.md) explains why the CPU
computation realizes those hypotheses. The kernel checks the mathematical
implication, the finite comparison rule, the prime steps and the outer
mexes. The C++ loops, the compiler and their execution remain outside
Lean. The isolated-point lemma applies to the producer. Its mask
implementation has no formal refinement proof either.

The file prints axiom dependencies for the principal theorems. Their
union is `propext`, `Classical.choice` and `Quot.sound`. All finite
propositional computations in the Lean file use `decide +kernel`.
