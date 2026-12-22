# What the Lean files verify

**None of the three theorems of this page is proved in Lean.** The files cover general lemmas that the proofs use, and some finite data for the case of three distances.

Run `bash lean/check.sh`. We used Lean 4.33.1. The script needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. If it is not at `~/lean/formal-conjectures`, set the variable `FC` to its place. The script reads the toolchain version and the library paths from that checkout and does not change it. It fails if a file does not compile, if `sorry` occurs, or if an axiom other than `propext`, `Classical.choice` and `Quot.sound` occurs.

## General lemmas for every number of distances

These six files support [proof-every-distance.md](../proof-every-distance.md). They use Mathlib and contain no finite data.

* [Cuts.lean](Cuts.lean) proves the reindexing rule for one lag in §1. Positions are a type with an old and a new successor permutation. The cut position is the last position of the left half. The gap hypothesis rules out reaching a cut in 1 through $`k-1`$ old successor steps from a cut. Given a reindexing of the crossing list for each offset at lag $`d\le k`$, the theorem builds a permutation that reindexes the whole list of pairs at that lag. For many simultaneous cuts the index type is the disjoint union of their index sets.
* [Plane.lean](Plane.lean) proves the additive coset reindexing statement, even with arbitrary letters off the coset. It also checks the comparison projection in (5) and the point formula (3), including both zero cases. The proof that the columns of (3) come from independent forms is on paper.
* [Routing.lean](Routing.lean) proves the four-permutation commutator identity when the two supports share exactly the center, the helper identity with five distinct indices, and the correction (6) with two triples. The permutation named `tri x y z` sends $`x`$ to $`y`$, $`y`$ to $`z`$ and $`z`$ to $`x`$ for distinct arguments.
* [Connected.lean](Connected.lean) uses `One` to require that all points are in the same orbit, including every fixed point. It proves that a one-cycle routing through marked positions connects all paths visiting the marks, that cycling one representative of each old orbit joins the orbits, and that the carry with two factors has one cycle. It also proves the local return calculation, assuming the path and coverage hypotheses of §4, and the insertion lemma for any number of extra indices that subdivide main routes.
* [Allocation.lean](Allocation.lean) proves that a family of fewer proper affine equations than the field order can be avoided simultaneously. It verifies that nonzero linear forms on different input coordinates give distinct functions, that an offset on a separate coordinate cannot cancel the base term, and that injective heights give disjoint horizontal translates. The generic slope argument, the lists of functions, the coordinate changes and the counts of §3 are on paper.
* [Counting.lean](Counting.lean) proves that the number of circles is odd from the block residues and the total number of ordered pairs. It also proves the assignment theorem by Hall's theorem, using fibre loads, state sizes and degrees. It counts directly from circles to states, which is equivalent to the double count in §7.

## Finite data for three distances

These two files support [three-distances-explicit.md](../three-distances-explicit.md). They use only Lean's standard library. All 139 statements in `AttachmentData.lean` are proved by `decide +kernel`, and Lean reports no axioms for them.

* [Balance.lean](Balance.lean) is copied from the [earlier page](../../three-distance-circular-designs/README.md). `Circle.permTest` checks a listed permutation together with its inverse. `tourTest` checks that a path visits all states once and returns to zero. Lists are stored as packed natural numbers, low digits first.
* [AttachmentData.lean](AttachmentData.lean) is written by [checks/make_lean.py](../checks/make_lean.py). The program gives lists and their inverses, and Lean evaluates every test on them. `verify.sh` writes the file again and compares.
  * `route25Cycle` and the six `route25Projection` statements: the permutation in `p25.txt` is one cycle of length 625 and passes the six crossing comparisons of §2.
  * `markCheck` and `markOrder`: the 24 marked blocks with their directions, and the order in which the joined circle meets them.
  * `switchPermutation` and `attachmentCycle`: the switch of §3 and its single cycle on 25 cuts.
  * `R…Bijective` and `R…Lists`: the six pair lists before and after the switch agree.
  * `window…`: the letters of a listed circle can be renamed so that its two chosen windows show the required letters. This is checked at order 26 for all 24 patterns, and at every order 17 to 33 for block zero.
  * `first…` and `later…`: the two windows of §1 have six different letters at every order 17 to 33.

The earlier page has its own Lean proof that the circles of orders 17 to 33 are balanced at three distances. It is not repeated here.

## What is not in Lean

* Wilson's theorem and the existence of the seed circle ([seed.md](../seed.md)).
* The geometry of the reserved windows, the choice of directions, and the single cycle in 17 boundaries.
* The splitting estimates, the recursive packing and the final assembly of the general proof.
* For three distances: the 71 joins of Lemma 1, the collections, Lemma 3, the range from 1,700,000 to 8,000,000 and the induction beyond it.
* Everything in [prime-power-orders.md](../prime-power-orders.md).
* The three theorems themselves.
