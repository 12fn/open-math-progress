# Filling gaps in Morgan's catalogue of E-optimal block designs

> **Checking status (22 December 2026):** computer search with exact checks. The designs and counting obstructions are checked in Lean, but the list of candidate graphs, the 12-block searches and the statistics are not. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to credits, the scope of the comparison and the wording about difficulty, all applied. Re-checked on our other machine by a separate AI session: separately written programs repeated the list of candidate graphs, the check of every design, the exclusions and the 12-block search. That session found no mathematical error. It did not have the catalogue files. It asked for corrections to wording and packaging, and these are made here. **No human expert has reviewed it.**

**Result.** All 13 ten-treatment matrices listed as unsettled in the DesignTheory.org catalogue on 22 December 2026, and seven rows its design table leaves empty, have designs, with no block used twice. For ten treatments in 30 blocks of five there are therefore exactly **80** E-optimal information matrices, up to relabelling the treatments. All of this is a computer search with an exact check, and the search itself is easy today.

## The gaps

An incomplete block design assigns $`v`$ treatments to $`b`$ blocks of $`k`$ plots. It is E-optimal if the worst contrast between treatments is estimated as precisely as possible. J. P. Morgan's [*Optimal Incomplete Block Designs*](https://doi.org/10.1198/016214506000001329) (JASA 102 (2007) 655–663; [preprint](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/library/preprints/T05-476.pdf#page=13)) lists the matrices such a design must have, and an online catalogue lists the designs. We read the preprint of 24 July 2006, not the journal version. The open cases below are those shown in the online catalogue on 22 December 2026. A design may exist elsewhere under another name. In the preprint (§5, p. 13) the ten-treatment case is the exception “where design existence for some of the 89 E-best graphs remains unsettled.”

A graph is *E-best* when its discrepancy matrix has the smallest possible largest contrast eigenvalue, whether or not a design exists. The [catalogue file for 30 blocks](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/database/v-q-k-b-ext/v10-q6-k5-b30-ext1.ig.txt.bz2) says:

> The 13 E-best graphs for which design existence is unsettled are #19,22,23,25,26,36,57,62,68,77,79,82,87

The [design table](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/database/v-q-k-b-ext/) also lists 22 rows with no design. We treat seven of them. The other 15, at 14 and 15 treatments, are not treated here. For six of them (14-9-5-70, 14-9-6-77, 14-10-5-98, 14-10-6-35, 14-11-5-126, 14-11-6-84, in the order v-q-k-b) [initial/cert/](initial/cert) contains one design each from the first search; we claim nothing about them, and check.py does not test them.

## Ten treatments, blocks of five

G1 to G89 are the catalogue's graph numbers, and $`j\ge0`$ is any integer. The comparison is over all designs, including unequal replication and repeated treatments within a block.

| Blocks | Classes | Exact list |
|---:|---:|---|
| 12 | 8 | G1, 2, 5, 6, 24, 27, 31, 37 |
| 30 | 80 | all except G38–44, 52, 63 |
| 48 | 87 | all except G38, 39 |
| 66 | 88 | all except G38 |
| 84 + 18j | 89 | all |

The catalogue already had designs for 67 of the classes at 30 blocks, the nine exclusions there, and the complete list at 12 blocks. All 80 classes at 30 blocks can be attained with distinct blocks. The archive's designs for 28 of its 67 classes repeat blocks; simple ones are given here.

The exclusions at 30 blocks come from counting. Any five treatments fill 75 plots. Spread as evenly as possible over 30 blocks they still meet in 60 pairs, but each excluded graph has five treatments that need only 50 to 59. This is the subset-counting method of Morgan's Appendix B.

## Seven further settings

Here $`q`$ is the concurrence excess, the remainder when $`r(k-1)`$ is divided by $`v-1`$, with $`r`$ the replication. Each row gives every optimal class.

| v | q | k | Blocks | Classes |
|---:|---:|---:|---|---|
| 12 | 2 | 5 | 120 + 132j | G1, G2 |
| 13 | 4 | 5 | 65 + 39j | G1 |
| 14 | 3 | 5 | 84 + 182j | G1 |
| 14 | 3 | 6 | 56 + 91j | G1 |
| 14 | 3 | 7 | 40 + 26j | G1 |
| 14 | 5 | 6 | 63 + 91j | G1 |
| 14 | 5 | 7 | 58 + 26j | G1 |

The 14-treatment graphs with $`q=3`$ and $`q=5`$ are stored in the catalogue as 1-complements, so their discrepancy matrices can contain −1. Larger block counts come from adding balanced incomplete block designs, which may repeat blocks.

Four smaller counts satisfy the arithmetic conditions but cannot realize G1: 26 blocks at 13 treatments, 14 blocks at 14 treatments with $`q=3`$, and 6 or 32 blocks at 14 treatments with $`q=5`$. Morgan's catalogue already records these exclusions and lists the E-optimal designs at 26, 14 and 6 blocks. The short proofs here are independent checks. We do not determine the best design in 32 blocks.

## How hard this was

We found the designs with a general-purpose constraint solver (OR-Tools CP-SAT) and symmetry-based searches. This is routine with current software: a direct solver model finds each of the 13 ten-treatment designs in well under a second. The GAP DESIGN package and the R package ibd also accept a prescribed concurrence matrix. What we add is the verified designs and the complete lists, not a difficult search.

## Checking it

With Python 3.10 or newer, and no downloads:

```sh
python3 check.py
python3 mutation.py
python3 formal.py
```

The first checks every design used in the claims against its graph in exact arithmetic, enumerates the E-best graphs and tests the exclusions. The second corrupts the data and requires each corruption to be caught. The third needs Lean 4.33.1. It checks 111 explicit designs and 91 counting obstructions in Lean. The reading of the catalogue files, the list of E-best graphs, the double-counting step from a design to its intersection sizes, the six exhaustive searches at 12 blocks, the extension to larger block counts and the statistical argument are outside Lean ([details](lean/faithfulness.md)).

The 94 target matrices are in [targets.json](targets.json) as plain integers, under the catalogue's graph numbers (89 + 2 + 1 + 1 + 1). The order of the treatments and the numbers come from the [DesignTheory.org graph files](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/database/v-q-graph/) by J. P. Morgan and colleagues. The check finds the same list of matrices, up to relabelling, by its own search. Only the numbers and the order of the treatments have to be taken from the catalogue. To compare everything with the catalogue itself:

```sh
bash fetch.sh
python3 check.py --source
python3 mutation.py --source
```

The first line downloads 14 files into [source/](source/README.md) and checks their SHA-256 hashes. The `--source` option compares the matrices, their numbers and the designs at 12 blocks, checks the 67 archived designs at 30 blocks, and tests that the seven rows are still marked “No design”. It will fail once the catalogue changes. [verification.txt](verification.txt) is our output.

The designs are JSON files in [cert/](cert) and [initial/cert/](initial/cert). File names give v, q, k, b and the graph number. [catalogue.csv](catalogue.csv) is the index, [proof.md](proof.md) the proof, [PRIOR_WORK.md](PRIOR_WORK.md) the credits and [CONJECTURES.md](CONJECTURES.md) an unproved pattern.
