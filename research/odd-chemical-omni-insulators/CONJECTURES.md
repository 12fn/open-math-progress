# Unproved patterns

These are tentative conjectures about **odd**, connected simple graphs of maximum degree three satisfying (1). None of the following proposed optima is established. The sample was selected by construction, heavily favouring relatives of known small dense examples.

## Evidence and replay

* `bash verify.sh all` checks the exclusion through odd order 21. `bash verify.sh degree` checks the independent exclusion of 0, 2, 4, 6, 8, 10 and 12 trivalent vertices at any odd order, with zero handled by the cycle and bridge arguments. The proofs explain the scope of both searches.
* `python3 samplecheck.py` independently verifies every graph in the exploratory sample. The columns in **sample.txt** are order, number of threes, absolute determinant, triangle count and frequency. These are **538 labelled outputs with repeats**, not an isomorphism census. The following are the order marginals.

|Order|49|51|55|57|59|61|63|65|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|Outputs|12|30|101|131|51|151|54|8|
|Triangle-free|0|0|0|0|8|5|4|0|

The trivalent counts 24, 28, 30, 32, 34 occurred 30, 129, 24, 311, 44 times. To re-create the exploratory sample with the dependencies in the discovery README, run

```sh
python3 discovery/reduce.py | python3 discovery/sample.py | gzip -n > replay.gz
python3 samplecheck.py replay.gz | diff - cert/sample.txt
```

The search used a signed 9-vertex input and 15 transcribed 11-vertex inputs. It retained sparse congruences and tried at most 100 queue pops per input. It restricted row moves to at most four added rows with coefficients ±1 and entries of absolute value at most one after the move. It merged states by a coarse row statistic. Splitting was attempted only at estimated size at most 57, testing the binary partitions and spending at most eight two-vertex sign repairs. Those restrictions are heuristic. In particular a missing size in the table need not be impossible. Order 53 follows immediately from the 49 seed.

## 1. The minimum trivalent count is 24 (unproved)

The degree computation rules out everything below 14. The exact tests on the compressed matrices produced no survivors for k below 12. At 12 all 20,056 survivors failed the middle-vertex conditions. This second obstruction and the repeated appearance of 24 in the sparse expansions suggest a substantial cost in trivalent vertices. The missing cases are 14, 16, 18, 20 and 22. The direct signed kernel run stops at 12 because each new pair of vertices adds three parity bits and more sign choices on a rapidly growing list of kernels. The divisibility argument only constrains the determinant, and gives no corresponding sharp bound on k. An attempt to start from small signed hollow inverses with tripartite support and to allow cancelling pairs of incidences also failed to improve the construction. There the bottleneck was finding compatible binary splits at every vertex simultaneously.

## 2. The minimum order is 49 (unproved, low confidence)

The order run and 12 hits at 49 motivate this candidate, particularly because reducing the number of added sign corrections repeatedly led to this same endpoint. All odd orders from 23 to 47 remain outside the exclusion. The direct order search runs into the cost of both kernel generation and enumeration of the path lengths. The signed search escapes the order limit but only explores certain changes of basis and expansion trees. Annealing a signed matrix to make its inverse diagonal vanish was insufficient. In particular the signed order-nine hit did not give a feasible split by the tested rule. The trivalent-count conjecture alone would not prove this one.

## 3. Triangle-free minimum 59 (unproved, low confidence)

The sample has 274 outputs below 59, all with triangles. Its first triangle-free outputs occur at 59, including a verified girth-seven seed. This suggests a possible extra cost to avoid short cycles. The crossing gadget search gave planar examples, but the chosen crossings could leave the triangles intact. Lengthening an edge by four destroys its triangle at an order cost. Neither procedure rules out a different construction below 59. The only general order exclusion here is still through 21.

## Effects of the search design

Absolute determinants were 32 in 520 outputs and 512 in 18. Congruence by elementary row and column changes preserves determinant. Eliminating the inserted signed path pivots preserves absolute determinant. This clustering is thus strongly tied to the inputs. I do not conjecture a two-value determinant law. Likewise the observed planar thresholds are upper bounds from a particular crossing construction, with no search of planar graphs near those thresholds.
