# A further pattern, not proved

**Conjecture on cyclic symmetry.** For every odd $`v\ge23`$ and every odd $`v\le s\le2v-1`$, there is a code attaining the bound with the following additional structure. For some $`g\ge\lfloor v/10\rfloor`$, a common cyclic shift acts on $`p`$ layers of size $`g`$ in V and $`q`$ layers of size $`g`$ in S. All remaining coordinates are fixed. The number of fixed V coordinates is at most $`v/2`$. The permitted pairs $`(p,q)`$ are
```math
(4,4),\ (4,6),\ (4,8),\ (8,10),\ (8,14),
```
with only the first three needed for $`v\equiv1\pmod4`$. The words entirely on the fixed coordinates meet the rounded bound there. Every other word has at most one fixed coordinate and belongs to a full orbit of length $`g`$.

**Evidence.** Run `python3 audit.py`. Every admissible second length was checked for all odd $`23\le v\le79`$ and for $`v=165,175,191`$. The observed choices for the 1,021 cases were as follows.

| First length mod 4 | (4,4) | (4,6) | (4,8) | (8,10) | (8,14) |
|---|---:|---:|---:|---:|---:|
| 1 | 292 | 119 | 36 | 0 | 0 |
| 3 | 129 | 171 | 197 | 62 | 15 |

The checker validates the order lower bound and the fixed-point bound and reports the actual layer counts. For example (23,37) uses period 2. The construction is biased toward large periods and a small number of layers, so these frequencies say nothing about necessity or typical random codes. The evidence is the success of the restricted family across the whole sampled range, including many consecutive second lengths and both endpoints. With this order bound only linearly many moving base words would be needed.

**Why it remains open here.** Counting orbit slots gives necessary capacity and divisibility checks but does not assign phases with distinct pair differences. For even periods the antipodal pair within a layer is especially problematic, since its half-turn repeats the pair. Direct swapping without symmetry produced a code at (23,37) but gave no group action. The orbit search succeeded there with more steps. At (165,329) and (191,381) two-million-move runs still had six conflicts apiece for the initial choices $`(41,1,1)`$ and $`(47,3,5)`$ of period and tail sizes. Longer or differently parameterized searches succeeded. They give no termination argument for general lengths. Finally the proved recursion can truncate groups and choose heavy labels arbitrarily. Neither operation guarantees a compatible long cyclic action across the block and group codes. I have no proof extending the observed symmetry to all orders.
