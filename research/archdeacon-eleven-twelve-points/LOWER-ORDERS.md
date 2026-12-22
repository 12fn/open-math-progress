# Complete lower-order tables

A score is a number of non-planar four-subsets. Cutoffs are inclusive. Each class allows arbitrary relabelling and simultaneous reversal of all rows. A histogram entry $`s\mapsto f`$ counts $`f`$ classes at score $`s`$. All omitted scores from zero through the cutoff have frequency zero.

## Tables used by the search

| Order | Cutoff | Classes | Minimum | Histogram |
|---|---|---|---|---|
| 4 | 0 | 1 | 0 | 0 → 1 |
| 5 | 1 | 1 | 1 | 1 → 1 |
| 6 | 4 | 2 | 3 | 3 → 1, 4 → 1 |
| 7 | 10 | 5 | 9 | 9 → 5, 10 → 0 |
| 8 | 21 | 237 | 18 | 18 → 3, 19 → 12, 20 → 50, 21 → 172 |
| 9 | 38 | 5,211 | 36 | 36 → 421, 37 → 0, 38 → 4,790 |
| 10 | 63 | 26,967 | 60 | 60 → 37, 61 → 516, 62 → 4,407, 63 → 22,007 |

The minima are global by the cutoff induction in [METHOD.md](METHOD.md). In particular, the empty bins at 10 for order 7 and 37 for order 9 were included in the search.

Files `data/n4.txt` through `data/n10.txt` contain the sorted canonical representatives. A line gives the rows in increasing vertex order, separated by spaces. A character is a vertex, with `A` reserved for 10. The first symbol is the least in each canonical row. See [C++ output](data/search.log), [independent recount](data/recount.log) and [comparison](data/audit.log).

## Unrestricted tables

Here the cutoff includes every possible score. The search still avoids symmetry duplicates. See [C++ output](data/all.log) and [Python recount and Burnside calculation](data/recount-all.log).

| Order | Cutoff | Classes | Minimum | Histogram |
|---|---|---|---|---|
| 4 | 1 | 3 | 0 | 0 → 1, 1 → 2 |
| 5 | 5 | 50 | 1 | 1 → 1, 2 → 1, 3 → 7, 4 → 12, 5 → 29 |
| 6 | 15 | 134,180 | 3 | 3 → 1, 4 → 1, 5 → 6, 6 → 37, 7 → 144, 8 → 523, 9 → 1,869, 10 → 4,971, 11 → 11,981, 12 → 22,098, 13 → 32,109, 14 → 32,508, 15 → 27,932 |

For each order, the two sums below count fixed systems over all permutations without and with reversal. Adding them and dividing by the group order gives the orbit total.

| Order | Labelled systems | Ordinary sum | Reversed sum | Group order | Burnside total | C++ total |
|---|---|---|---|---|---|---|
| 4 | 16 | 72 | 72 | 48 | 3 | 3 |
| 5 | 7,776 | 9,360 | 2,640 | 240 | 50 | 50 |
| 6 | 191,102,976 | 191,350,080 | 1,869,120 | 1,440 | 134,180 | 134,180 |

## Independent comparisons

Python checked the format, canonical form, strict order and literal score of **every** entry in all ten tables. Its histograms and totals equal the C++ output. It also ran a separate search over complete row permutations. The last column compares the actual sets of representatives, a stronger check than histogram agreement.

| Order | Scope of Python row search with first row fixed | Qualifying labelled leaves before normalization | Class set |
|---|---|---|---|
| 4 | All 8 products | 1 | Identical |
| 5 | All 1,296 products | 5 | Identical |
| 6 | All 7,962,624 products | 35 | Identical |
| 7 | Conflict pruning at 10 | 210 | Identical |
| 8 | Conflict pruning at 21 and root symmetry | 2,729 | Identical |

See [orders 4–7](data/product.log) and [order 8](data/product8.log). The unpruned domains with one row fixed at orders 9 and 10 already have about $`4.16\times10^{29}`$ and $`2.82\times10^{41}`$ products. For those orders the Python exhaustive check uses compatible parent pairs. It also runs at orders 5–8 for comparison.

The next table shows the [weighted check](data/mass.log). Completions count all choices before any score or deletion-rank pruning, counting both orders of distinct sides. The weights are rational sums from [the orbit identity](METHOD.md). The first table gives the class counts. Both sides matched exactly in each score bin.

| Order | Ordered completions | Score → common weight |
|---|---|---|
| 5 | 162 | 1 → 3/2 |
| 6 | 9,472 | 3 → 5/2, 4 → 10 |
| 7 | 73,600 | 9 → 69 |
| 8 | 1,083,672 | 18 → 91/2, 19 → 555/2, 20 → 682, 21 → 1,121 |
| 9 | 191,347,646 | 36 → 24,505, 38 → 140,702 |
| 10 | 9,447,820,928 | 60 → 2,427, 61 → 45,855, 62 → 656,391/2, 63 → 1,222,333 |

## Planted systems

The generator in `plants.py` does not draw its examples from a class file. For row $`i`$ take the remaining vertices cyclically after $`i`$ in increasing order modulo $`n`$. Put $`j`$ in the first list when $`(i+j)\bmod n<\lfloor n/2\rfloor`$, and in the second list otherwise. Concatenate the first list and the reversed second list. To change a pair, toggle list membership for that pair at both ends.

The unmodified constructions have scores 0, 1, 3, 9, 18, 36 and 60 at orders 4 through 10 and each appeared in the corresponding table. The following boundary examples were also found.

| Order | Toggled pair | Recounted score | Where found |
|---|---|---|---|
| 6 | (0,2) | 4 | At cutoff 4 |
| 8 | (0,2) | 21 | At cutoff 21 |
| 9 | (0,7) | 38 | At cutoff 38 |
| 10 | (0,2) | 63 | At cutoff 63 |
| 10 | (0,5) | 64 | Isolated join at 64, excluded at 63 |

For the score-64 plant, the two smallest deletions both score 36 and normalize to the same parent. Feeding this one class to the C++ join tests the repeated-parent case. It produced 61 classes from this restricted input, with minimum 60 and histogram 60 → 1, 61 → 1, 62 → 5, 63 → 17, 64 → 37. Python recounted all 61 and verified the planted class. This is a test fixture and gives no total for all order-10 classes through 64.

At order 11 the [unmodified construction](data/base11.txt) scores 100 by literal recount. It illustrates attainability only. See [the plant log](data/plants.log). The raw constructions and their modifications are saved as `data/baseN.txt`, `data/edgeN.txt` and `data/above10.txt`.
