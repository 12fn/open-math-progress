# Meaning and scope of the Lean statements

The toolchain is pinned to the formal-conjectures version 4.33.1. These proofs need only Std. The script `python3 formal.py` from the project root reconstructs the expected source strings, checks byte equality, runs both files on one Lean thread, audits all printed dependencies and makes a temporary mutant. It requires Lean to refute that mutant. Direct kernel rechecking from this directory also works with `lean -j1 Designs.lean` and `lean -j1 Bound.lean`. The two text templates contain the definitions. The generator inserts the data and finite instances.

## Positive statements

In `Designs.lean`, a witness consists of one natural number per treatment, in DTRS order from 0. Bit h records incidence in block h. The bounded row values define a binary incidence matrix exactly as in Morgan (3)–(4).

* `weight n` sums the low n bits by ordinary quotient and remainder. The bound on every row rules out unused high bits.
* `column` packs the current low bits, first row least significant. `columns b` reads a column then shifts every row, exactly b times. The column weights check k and `distinct` compares every column with all later ones.
* Row weights check r. `products` intersects each row with each later row and counts the shared blocks. Its output is the strict upper triangle of the incidence Gram matrix, ending with the empty list.
* `realizes v b k r T` checks all these predicates. The data theorems exhibit a witness for the specified T. The target is the graph's matrix in `targets.json` plus the pair baseline off the diagonal. That matrix was computed from the graph's own note and edge multiplicities in the catalogue, and `check.py --source` repeats this step. For a balanced increment the discrepancy is zero. Thus the numeric T in each theorem can be audited against its independent XML or BIBD specification.

Names encode v, q, k, b and the graph ID, or v and k for a BIBD. There are 89 ten-treatment witnesses at 30 or later, eight at 12 (the catalogue's own designs, which the generator reads back from this file and checks against their targets), eight at higher orders and six balanced increments. The simple 30-block witnesses replace the archival representatives for these checks. The 20 designs of the first search that belong to the claims are tested separately by Python, and so is the archive of 67 designs with the option `--source`.

## Obstructions

For a subset S of at most six points in a binary design let L list its intersection sizes with successive blocks. A `Fin 7` value is an integer from 0 through 6. The definitions `hits` and `pairs` sum these values and their binomial coefficients of order two. In any realization these sums must equal r times the subset size and the sum of the corresponding pair concurrences, by double counting. The proof of this link is in the paper argument.

`Bound.lean` proves the tangent inequality for all needed intersection sizes and slopes 0 through 3. It sums it by induction on a list of arbitrary length, then eliminates any proposed totals below the bound. Each of the 91 instances gives the subset as a comment and the actual list of required pair counts in the proposition. The counts cover 75 exclusions at 12, nine at 30, two at 48, one at 66 and four at higher orders. All finite data proofs use `decide +kernel`. The dependency audit reported only propext and Quot.sound across both files.

## Boundary

Lean proves the explicit incidence predicates and the impossibility of the stated intersection totals. XML parsing, conversion to numeric targets, identification of these predicates with the statistical model, the six residual row searches at 12 blocks, exhaustive spectral classification and extension to arbitrary block counts are outside the Lean proof. These parts use the separate exact checker and mathematical argument. No completeness claim depends on trusting the discovery solver.
