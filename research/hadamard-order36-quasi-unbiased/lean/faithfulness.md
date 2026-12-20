# How the Lean result matches the question

The definitions follow [Araya, Harada and Suda, §2.1](https://arxiv.org/pdf/1504.01236#page=4)
and the order-36 entry with parameters (9,144) in [Table 1](https://arxiv.org/pdf/1504.01236#page=12).
All names below except the input constant are in namespace `Eight`.

| Source notion | Lean in [Main.lean](Main.lean) |
|---|---|
| A square matrix of order 36 | `Mat` is `Matrix (Fin 36) (Fin 36) ℚ`. Indices start at zero. |
| Hadamard | `Hadamard A` requires entries 1 or −1 and the ordinary matrix equality A Aᵀ = 36 I. |
| Weighing matrix of weight 9 | `WeighingNine W` requires entries 0, 1 or −1 and W Wᵀ = 9 I. |
| Quasi-unbiased at (9,144) | `Quasi A B` applies that predicate to (1/12) • (A Bᵀ), since the positive square root of 144 is 12. |
| Eight mutually quasi-unbiased matrices | `Family H` requires injectivity on `Fin 8`, Hadamardness throughout, and the relation in every ordered pair of different indices. |
| Requested existence | `pair_exists` gives two distinct Hadamards and their relation. It follows from `eight_exist`. |

The coefficient field is rational to express division exactly. All entries
are restricted to the indicated finite sets, so the same matrices satisfy
the paper's equalities over the reals under the natural embedding. The
diagonal entries of W Wᵀ count the nonzeros in each row. The transposed
relation in the family gives the column counts as well.

## Proof and data

* [Data.lean](Data.lean) contains only a list of lists of binary numerals.
  The low bit corresponds to the first column. A 1 bit denotes −1.
  `entry` consumes one bit per column. The theorem concerns exactly 36
  columns, so any higher bits would be irrelevant. [encode.py](encode.py)
  makes the transcription from [family.txt](../family.txt) reproducible.
* `test` checks eight lists of length 36, within-list distances of 18
  for different positions, and between-list distances of 12, 18 or 24.
  `pairs_sound` relates the triangular loops to all increasing pairs.
  `between_symm` and symmetry of XOR handle reversed pairs.
* `spread` places each bit in its own base-64 digit. XOR marks exactly
  the differences. `dist_correct` proves that reduction modulo 63 gives
  their count for lengths below 63. `inner` proves the dot-product
  formula by induction. `within_sound` and `between_sound` transfer
  these checks to entries of matrix products. `col_gram` and `weigh`
  establish the rescaled Gram identity.
* `verified` proves `test certificate = true` by `decide +kernel`.
  `sound` proves the implication to the family statement for arbitrary
  validated data. Both final theorems print dependencies
  `[propext, Classical.choice, Quot.sound]`. No executable evaluator
  supplies evidence to the kernel.

Run the commands in [RESULT.md](../RESULT.md) from the project root.
The fixed-matrix optimization and the general upper bound are separate
results outside the Lean formalization.
