# Coverage audit

**Passed.** The unrestricted run excludes order 28 for the specified construction. This is a computer-assisted proof with replayable C++20 code. It has not been formalised in Lean. We checked the graph coverage in two ways, reviewed the pruning arguments, and verified the records for all searched inputs. See the [proof](proof.md) and [reproduction instructions](REPLAY.md).

* The original [base verification](base/audit-opus/AUDIT.md) is sufficient for the 34 certificate. We also recovered the multiplicity and replication checks from [its independent checker](base/audit-opus/refcheck.py), with no errors. We verified the scope of the construction in [§2 of Forbes–Rutherford](https://arxiv.org/pdf/2409.10159#page=2).
* [controls.sh](controls.sh) regenerated the girth-seven and bipartite lists byte for byte. [recheck.sh](recheck.sh) repeated the independent labelled counting and price checks from the base and ran the new solver on all 21 girth-seven graphs and all 188 outstanding bipartite graphs. The [log](recheck.log) records 486,144,000 with the fixed tree and 1,815,067,494,583,200 labelled triple systems respectively. None of the symmetry-based exclusions at 28 is needed.
* [mass.cpp](mass.cpp) checks the stored graph predicates, connectedness, specified labels and pairwise nonisomorphism. The labelled count totals in [connected.log](connected.log) include the full multiplicity for automorphism orders. An earlier run without the explicit connectedness and label assertions had the same totals. The separate [girth-five direct count](tally5.log) agrees exactly.
* The scalar rule for the inverse update relies only on the displayed integer bounds, including the zero-vector fallback, and the cover recursion never assumes a primitivity or symmetry property for a solution. The vector implementation uses 128-bit SVE2 instructions with four 32-bit lanes. I independently rebuilt it using the flags in replay.py and checked byte equality with the scheduled executable before the switch to these batches. The scalar and vector nodes agree on the two samples in [skipbench.log](skipbench.log) and [veccheck.log](veccheck.log). The portable replay can use skip.cpp throughout the later ranges.
* The short arguments at 16 and 22 have been checked separately, including the trace contradiction on the 21-dimensional rational subspace. They do not require any code. Existence at 10 and from 40 onwards uses the published construction.
* At 07:22 UTC the [girth-six direct count](tally6.log) also agreed. The two counting methods give the following labelled totals with the initial cycle and outside attachments prescribed.

| Girth | Distinct representatives | Labelled by direct count | Labelled by orbit sum |
|---|---:|---:|---:|
| 5 | 825840 | 78804289006192189440000 | 78804289006192189440000 |
| 6 | 319821 | 519508123445735424000 | 519508123445735424000 |

## Checks on the cover runs

Every interval spans 200 graphs except for the last partial interval of each girth. The independent path in [replay.py](replay.py) regenerated both lists, checked their bytes, compared the two labelled counts, and reran the base controls successfully. See [generation-check.log](generation-check.log). All 319821 girth-six graphs received a negative search result, with 19403871131 recursive nodes recorded. The first 40000 were processed by exact.cpp and the remainder by sve.cpp.

The additional [cross-check](crosscheck.py) selects a deterministic full 200-graph interval in each of the 115 files. It uses ix.cpp for intervals originally checked with exact.cpp, exact.cpp for intervals checked with ix.cpp, and the scalar skip.cpp for intervals checked with sve.cpp. This is a check on implementation consistency. Shared mathematical reasoning, the clique construction, and portions of the code are common to these variants. The [second runs](cross.log) all finished and found no cover.

## Final coverage of the unrestricted search

All three initial assignments exited with success, as did the subsequent shared queue. The consolidated [index](index.txt) has 5730 records. The input ranges, input checksums, verdicts and node counts for **all 115** repeated batches agree with that index, covering 23000 graph inputs. Use `python3 -B crosscheck.py` to repeat this comparison. The remaining batches have the original exhaustive search, without a second solver run.

As a separate check of index assembly, traversing the actual directory in sorted order, splitting each file by 200, checking every interval, reading every mask, verifying the cubic degree, bounds, absence of loops and input checksum, and requiring simultaneous exhaustion of the directory and interval list gave the following counts.

| Girth | Intervals | Graphs | Recursive calls | Recorded CPU seconds |
|---|---:|---:|---:|---:|
| 5 | 4130 | 825840 | 29371647751 | 36811.549 |
| 6 | 1600 | 319821 | 19403871131 | 25076.864 |
| Total | 5730 | 1145661 | 48775518882 | 61888.413 |

The CPU figures sum the original cover batches only. The number of recursive calls depends on the implementation. In particular the vector program and its scalar equivalent test some missing columns before making a recursive call. The exact search result is the absence of a cover at every leaf of the graph generation, including graphs with symmetries. The distinct high-girth control is additional to the table. No upper bound on success probability or statistical inference enters this exclusion.


The [final integration check](finish.log) finished with `check PASS`. It recomputed the controls and labelled orbit sums and re-read the complete index against the original census. The separate [generation replay](generation-check.log) finished with `generate PASS`. These two checks complement the original exhaustive run. They do not constitute a second run of the whole exact-cover phase. Compiler, hardware and the stated mathematics remain part of the trust assumptions. A reviewer can run all cover searches again using the scalar implementation from the source archive.
