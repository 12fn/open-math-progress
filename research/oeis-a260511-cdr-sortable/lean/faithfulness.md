# What the kernel checks

Use `FC=~/lean/formal-conjectures ./run ./lean/check.sh` from the project root.
The script reads the toolchain name from FC and adds the built package
libraries to the search path. It uses Lean 4.33.1 and the Mathlib installation
from that tree. It writes nothing into FC.

The reference is [Adamyk et al., arXiv:1410.2353v4](https://arxiv.org/pdf/1410.2353v4).
Read the treatment of negative endpoint pointers in [proof.md](../proof.md#1-moves-on-words)
together with this mapping.

| Paper or verification concept | Definition or theorem in `Cdr.lean` |
|---|---|
| Inverse images in §1, pp. 4–5 | `Word` is a list of integers. `Valid n w` requires a permutation of the list 1 through n after taking absolute values. Thus zero and repeated magnitudes are excluded. `identity n` lists the positive preimages in order. |
| Opposite occurrences in §1 and Definition 5.1 | `Right` and `Left` list both positional orders of the two signed pairs. The positive integer k and the occurrence of both magnitudes in a valid word ensure k is an internal context. |
| Block flanked by the pointers, Definition 5.1 | `Step.right` reverses and negates the intervening list plus the later letter. `Step.left` does so with the earlier letter and the intervening list. `rc` is reverse followed by pointwise negation. `step_valid` proves both directions of validity preservation. |
| Adjacencies, Definition 1.3 | `Joined` lists the two signed forms. On valid words they are exactly consecutive letters with second equal to first plus one. `link` uses the latter test and `bonds` adds it over internal gaps. |
| Some sequence reaching the identity, Definition 5.3 | `Sortable n` is inductively generated from `done` and prepending one legal `move`. The former includes the empty sequence. `sortable_valid` shows this inductive definition cannot add invalid words. |
| Concrete side conventions | `paper_5_2`, `paper_5_12`, and `oeis_two` give the stated moves of Examples 5.2 and 5.12 and the two nontrivial moves from [A260511](https://oeis.org/A260511) at n = 2. The integer side conditions use `decide +kernel`. |

## From words to verification algorithms

* `step_iff_undo` proves that `Undo` inverts precisely one step.
  Its two constructors choose the other cut after or before the joined
  pair's gap. The arbitrary lists can be empty, including the list at an
  outer cut. `preds` takes the union over a batch.
* `Run` starts from the singleton identity and uses the reached and pending
  sets of `check.cpp`. `invariant` and `terminal` imply correctness of
  **every** terminating run. `finite_space` covers valid words by all sign
  choices on all permutations of the magnitude list. `drops` proves that
  every nonempty batch strictly decreases the number of valid states
  still unprocessed. `completion` proves existence of a terminal run
  by taking whole pending sets, and `result` combines existence and
  correctness.
* `increase` proves strict adjacency gain on all valid words. The left
  case follows from the right case by reversing and negating the whole word.
  `Local` is equation (1) in the proof, with the mark interpreted as a
  proposition. `local_iff` proves that any marking satisfying those
  equations agrees with `Sortable` on every valid input. The direction
  from a set bit to sortability uses recursion on the length minus the
  adjacency count.
* In `Bits.lean`, `Packed.read_permute` proves the shift-and-mask operation
  of `local.py` reads the destination bit at the XOR-transformed sign
  index. Its hypothesis `LowMask` asks for exactly the complementary
  bit-selector on in-range indices. Use the finite restriction of the
  Python complement to those indices. This suffices because the inputs
  are finite rows and the exchanges preserve their range. The parser
  also compares whole integers to check zero padding. Each selected
  coordinate is distinct, so XOR of the powers of two in `delta` is
  their sum. In the Python loop a coordinate denotes magnitude one
  greater than that zero-based coordinate.

The printed dependencies are contained in `propext`, `Classical.choice`,
and `Quot.sound`. The three concrete move tests have no dependencies on
axioms.

## Boundary of the formalization

The general theorems apply at every length. The numerical results use
external finite checking. Lean does not read `truth.bin`, produce the
counts or verify the C++ or Python source. In particular, enumeration
and indexing, construction of the masks, the linkage of the packed data
to actual words, input/output, and histogram sums are audited by the
paper argument and independent executions. The contraction optimization
of the forward program has a paper proof and neither checker needs it.
