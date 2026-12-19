# Cup stacking on complete binary trees

**Result.** Every vertex of the complete binary tree of height h is a
solvable target for every h ≥ 4. This gives a computer-assisted proof
of Conjecture 30 of Fay–Hurlbert–Tennant in the range asked here,
equivalently Conjecture 5.1 of Veselovac. It includes all leaves.

The [proof](proof.md) combines a uniform construction with finite
certificates. It builds on `research/cup-stacking-binary-trees/` and
[`allv2/`](../allv2/proof.md) at commit
`4b4bab0f0285435e5f7a6cb89e4187e816a97a47`.

## First new cases

The [128-move export](z6_1_16.json) sends a height-6 tree and its
parent to a sink 16 edges from the tree root. Two existing four-layer
conversions extend it to height 14. Together with the known leaf of
T_14, this solves the leaf of T_15. The corresponding height-7 exports
for distances [16](z7_1_16.json) and [17](z7_1_17.json) give the
last two depths of T_16.

| Tree | Depths replayed | Moves per solution | Stored leaf solution |
|---|---|---:|---|
| T_15 | 0 through 15 | 65,534 | [leaf15.json](leaf15.json) |
| T_16 | 0 through 16 | 131,070 | [leaf16.json](leaf16.json) |

The separate [target replay](moves.py) checked all 221 depth
representatives for 4 ≤ h ≤ 20, totaling 83,885,542 moves.
Every vertex at a given depth is equivalent by a tree automorphism.
See [moves.log](moves.log).

## Why the construction continues indefinitely

Write w = m+c for a tree of height m whose root is c edges from the
sink. Splitting at the root preserves w. For w ≥ 65,536 the proof
constructs an export at one smaller height L(w) ≤ w/4 for **every**
allowed length of the occupied path above the tree. This suffices at
all larger heights of the same weight. In particular it covers the
deep-target regime m ≥ c−2 at those weights.

The construction collects stacks at leaves and their parents on each
side. Stacks in the other half can reach any of these receivers at
the prescribed height. Two plays on 15 cups divide them as 6+9 or
7+8. Switching between them adjusts a divisibility constraint one cup
at a time. Pairs of consecutive packet sizes then let us correct the
individual receiver loads exactly. The same induction applied to the
bottom four layers supplies the packets for subsequent steps.

At smaller weights the checker verifies a finite collection of
exports and conversions. The proof fills the intervening heights by
removing four or seven layers at a time. Section 6 proves the target
statement by induction, using the longer descent of `allv2` where
needed for shallow targets. This does not require every small instance
of the sufficient condition in Theorem R.

## Verification

Run from this directory with standard Python 3 and assertions enabled.
Keep the sibling and parent data in place. The checkers use the standard
library and exact arithmetic. No solver or search run is needed.

| Command | What it checks |
|---|---|
| `python3 check.py` | All finite hypotheses [F1]–[F6], the numerical bounds, all depths of T_15 and T_16, and both stored leaf lists |
| `python3 check.py --expand` | The same checks plus move-by-move replays of all 2,377 recursive certificates and a level-21 example of each of the three larger constructions |
| `python3 mutate.py` | In-memory corruptions of moves, population instructions, arithmetic records, packet allocations, and coverage |
| `python3 moves.py` | All depths of T_4 through T_20 as complete legal move sequences |
| `python3 moves.py 17 17 --print` | Generate and verify a particular solution, then print its source and destination indices, one move per line |

For a quick check of the two saved leaf solutions using only the
original rules, run

    python3 - <<'PY'
    import json
    from verify import old
    for h in (15, 16):
        with open(f'leaf{h}.json') as file:
            moves = json.load(file)['moves']
        old.check_target_moves(h, h, moves)
        print(h, len(moves))
    PY

For the `moves.py` command use any height from 4 to 20 and a depth from 0 to
that height. The root has index 1, the children of v are 2v and 2v+1,
and the target at depth t is 2^t.

The [expanded verification log](finalcheck.log) records the 147
auxiliary exports, 1,676 certificates in `bank/`, 701 in `wide/`,
and 190,161 larger records in `bands.gz`, `sevens.gz` and `xs.gz`.
The certificates use gzip-compressed JSON. The three level-21 replays
include a complete export X(21,271) in 4,194,304 moves. The
[mutation test](mutate.py) rejected [11,991 corruptions](mutation.log),
including the removal of a required weight and a required export column.

* [check.py](check.py) is the entry point. [verify.py](verify.py)
  extends [the previous checker](../allv2/check.py) with recursive
  populations and an optional explicit expansion.
* [arithmetic.py](arithmetic.py) checks counts, demands, packet
  supplies and coverage. [packing.py](packing.py) also constructs
  and verifies the actual four packet counts per receiver, grouping
  identical assignments. [replay.py](replay.py) realizes example
  records in heap coordinates.
* [NOTES.md](NOTES.md) records the search, including abandoned
  arguments and corrections. [Search code](search/README.md) is
  retained separately and is outside the proof.

## Gaps and limits

* I know of no uncovered height or depth for h ≥ 4. The new proof
  is unrefereed and has no Lean formalization. The repository's Lean
  result for the root does not certify this extension.
* The finite part relies on the supplied files, the Python checkers
  and the mathematical soundness of the composition rules proved in
  Sections 1–6. Large instances use exact multiplicities. The explicit
  replays are additional checks and stop at the ranges stated above.
* The inherited loader also checks the old mixed states. The proof
  discards their table entries and uses only the inherited direct
  moves and ordinary band certificates. It needs neither the old
  asymptotic estimate nor the previous root theorem.
* The result concerns complete binary trees with all leaves at depth h
  and the lower bound h ≥ 4. No stronger small-height assertion is made.
