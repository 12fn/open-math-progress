# Mapping to Goddard, *Static Mastermind*

The target is the cell at positions 7 and colours 3 in §2, p. 226 of the [2003 journal article](https://combinatorialpress.com/article/jcmcc/Volume%20047/vol-047-paper%2017.pdf#page=2). Section 1 on pp. 225–226 defines the response and the minimum list size. The formalization is specialized to this cell.

| Mathematical object | Lean definition or theorem in namespace `MM` |
|---|---|
| Three colours, allowed to repeat | `Colour := Fin 3`. Paper colours 1 through 3 correspond to values 0 through 2. |
| Secret or question | `Word := List Colour`, restricted to length seven in `Solves`. |
| Number of exact matches | `black q s`, a sum of one per equal pair of aligned entries. |
| Black plus White | `overlap q s`, the sum of minima of the three `freq` counts. |
| All replies to fixed questions | `answers qs s`, the ordered list of `response q s = (black q s, overlap q s)` over one list `qs` independent of `s`. |
| Resolving list | `Solves qs` requires legal questions and that equal replies to the same list imply equal length-seven secrets. There is no extra query to name the inferred secret. |
| Exact minimum | `exact_minimum` proves existence of a solving list of length five and length at least five for every solving list. |
| Stronger obstruction | `four_collision` gives two different legal secrets with equal multiplicities of each colour and equal answers to any four legal questions. |

The choice of $`(B,M)`$ as the stored answer is lossless. Given Goddard's $`(B,W)`$, add to obtain $`M=B+W`$. Given $`(B,M)`$, the white count is $`M-B`$. The agreement between the sum of minima and the maximum over permutations is proved in the first section of [proof.md](../proof.md). This interpretation step is on paper. Lean starts from the sum of minima.

## Structure of the verification

* [Game.lean](Game.lean) defines the game. Its `matrix` function encodes each column as a base-three integer with row zero least significant. `matrix_black` and `hist_eq` identify all seven counters of [Lower.lean](Lower.lean) with the response statistics. `four_good` proves the necessary condition used in the search. `no_short` pads shorter lists to four.
* [Lower.lean](Lower.lean) defines `Good` by injectivity of those counters on words of the column list's length. `Best` maximizes the integer `rank` with base-81 digits written **least significant first**. This reverses the printed prefix order of the standalone checker. An unfinished matrix has form `s ++ p`, where `p` is the reversed chosen prefix. `Closed p` says no such completion is best. `has_best`, `branch`, and `better_sound` prove existence of a maximizer if any good matrix exists, exhaustive branching, and the symmetry rule, respectively. The proofs cover reordering positions, permuting rows, and one common permutation of the alphabet.
* [Verify.lean](Verify.lean) defines the small Boolean checks. [Witness.lean](Witness.lean) verifies the optimized collision calculation. The hexadecimal literal in `makeTable` has eight 28-bit entries per column. `localCheck` verifies **every** entry against its meaning as a biased difference of two contributions. Its extra digit 7 also denotes a pair of different colours. The supplied binary file uses only digits 0–6. `weight_eq` sums the differences and `unpack` uses the bound of seven on each base-16 digit of the two totals. `changed` ensures that the two inputs really differ. `check_sound` and `scan_sound` prove correctness for arbitrary input bits. Even an incorrect `skip` distance could not remove any required branch, since the scanned column range is determined separately.
* [generate.py](generate.py) groups certificate fragments into Lean numerals. Each generated batch proof uses `decide +kernel`. `Rules.join` joins adjacent intervals, and `Rules.branch` passes from all required children to a parent. The generated theorem `N0` is universal over systems satisfying these rules. [Main.lean](Main.lean) instantiates it with the proved rules. This process proves a mathematical obstruction, without any assumption about the origin, uniqueness or byte layout of the certificate. [check.cpp](../check.cpp) separately enforces the file format.
* [upper.py](upper.py) generates [Upper.lean](Upper.lean) with a proposed left inverse for the five-question transcript. It uses a hash table, but correctness does not rely on any hash property. Nine universal lemmas, one per initial pair of colours, check recovery of all remaining five entries via `decide +kernel`. `five_solves` deduces injectivity. The decoder is irrelevant on transcripts outside the image.

Run `FC=~/lean/formal-conjectures ./scope bash lean/build.sh` from the problem root. The script checks the pinned toolchain against FC. The proof only needs Std, which ships with this Lean release. It rebuilds the modules locally and prints dependencies of the final theorems. No generated table, code generator or external result is assumed correct by the proof.
