# Exhaustion by gluing two overlapping systems

The search in `search.cpp` uses only cyclic orders. There is no assumption about drawings, realizability, intersections or consistency between rows. This directory started with the task statement. The construction, cutoff calculations and tests were developed here without consulting another search or external counts.

## Choice of method

Consider the problem of finding a system with score at most 99 at order 11. One possible Boolean encoding fixes an anchor in each row, uses pairwise comparisons for the remaining linear order, imposes transitivity, and charges a bit to each four-set whose signs disagree. Even after fixing the first row, a direct product of the remaining row domains has $`(9!)^{10}`$ entries. A solver would have to recover structure across those domains. I first looked for a way to use the tight score bound on *two* overlapping restrictions. It gives the small joins below, permits exact class tables, and needs no solver or imported symmetry rules. I chose that method. I did not benchmark a SAT solver or use single-vertex extension.

At order $`m`$ the two inputs each have order $`m-1`$ and overlap on $`k=m-2`$ labels. For a fixed alignment there are only $`k^2 2^t`$ possibilities, where $`t\le k`$ counts coinciding gaps. In particular, at order 10 the actual input has 8,200,175 unordered compatible pairs before score pruning. At order 11 the partition for the sample has 17,731,200 such pairs. These counts come from grouping the lower-order output, without testing any completion at order 11 outside the sample.

## Scores

Write $`b(X)`$ for the number of non-planar four-sets and $`d_i(X)=b(X-i)`$. Deleting other labels just restricts the relevant cycles, so a four-set keeps its status in every restriction containing it.

For an ordered list of four labels, at each of its vertices take the sign of the other three in list order, positive if their induced cycle follows that order. The planar patterns in the question are exactly the two alternating sign patterns. Multiplying each sign by $`(-1)^i`$ at slot $`i`$ makes the test equality of all four adjusted signs. An adjacent swap of the list changes the two unmoved vertices' triple signs and changes the slot parity of the two moved vertices. Thus all four adjusted signs change together, up to permutation. This proves invariance under arbitrary reordering and hence relabelling. Global reversal negates all signs. The C++ routine `score` uses the XOR of the three cyclic comparisons of positions. There are two true comparisons for a positive triple and one for a negative triple, which distinguishes the signs.

## Why two deletions suffice

Every bad four-set survives exactly $`m-4`$ of the single deletions. Consequently

```math
\sum_i d_i(X)=(m-4)b(X).
```

Let $`T_m`$ be an inclusive cutoff and $`L_{m-1}`$ a proved lower bound at the preceding order. If at most one deletion scores at most $`T_{m-1}`$, the deletion sum is at least
$`L_{m-1}+(m-1)(T_{m-1}+1)`$.
It suffices that this exceed $`(m-4)T_m`$. Solving this strict inequality for the smallest integer previous cutoff gives

```math
T_{m-1}=\left\lfloor\frac{(m-4)T_m-L_{m-1}}{m-1}\right\rfloor .
```

Start with $`T_{11}=99`$, since the score is integral. The table gives the certificate for each choice. The lower bounds are verified **from the bottom order upwards**. Begin with all 16 assignments at order 4. Once a complete table through a cutoff contains a minimum, any system outside that table scores more, so that minimum is global. It can then be used in the next row. No step assumes a minimum from a higher order.

| Target $`m`$ | $`T_m`$ | $`T_{m-1}`$ | $`L_{m-1}`$ | Max sum allowed | Min sum with at most one qualifying deletion |
|---|---|---|---|---|---|
| 5 | 1 | 0 | 0 | 1 | 4 |
| 6 | 4 | 1 | 1 | 8 | 11 |
| 7 | 10 | 4 | 3 | 30 | 33 |
| 8 | 21 | 10 | 9 | 84 | 86 |
| 9 | 38 | 21 | 18 | 190 | 194 |
| 10 | 63 | 38 | 36 | 378 | 387 |
| 11 | 99 | 63 | 60 | 693 | 700 |

Thus both smallest deletion scores are within the preceding cutoff, including ties. In the unrestricted tests the bound is simply $`\binom m4`$ at every order. Every deletion is available there. The separate planted test at 64 uses only specified inputs and makes no census claim.

## Canonical form and alignments

A row is written starting at its least label. On a system of order $`r`$, choose the old label to receive 0, choose a first neighbor to receive 1, and choose one global direction. Read the chosen root row from that neighbor in that direction, assigning successive labels $`1,\ldots,r-1`$. Relabel every row and use the chosen direction in every row. The root now reads $`1,\ldots,r-1`$. Minimize the tuple of rows lexicographically over these $`2r(r-1)`$ frames.

The set of normalized images is invariant under the allowed group, since a relabelling transports the root and neighbor, and global reversal exchanges directions. Conversely every such image is obtained by an allowed transformation, so equality of minima implies isomorphism. Moreover **every** transformation onto a particular normalized image is among the frames. The preimages of 0 and 1 and the direction force all other labels. This also holds for a core of size three. In `canon` the comparison stops on a larger row prefix, which cannot beat or tie the current minimum. It retains every minimizing frame when maps are needed.

From each parent remove each possible label in turn, viewing it as a distinguished extra vertex or tip. Canonicalize the remaining core. Carry the **whole** parent along every minimizing frame, mapping the omitted vertex to the tip. Record the tip cycle and, for each core row, the index of the core symbol just before the tip. These data and the core reconstruct the parent uniquely. Store its score and each core vertex's deletion score too. Sort and remove equal records. There is no score cutoff on the core. Restricting to cores in the earlier output table would be unjustified.

Group by the exact canonical core, and pair records within a group **with repetition**. For any target system, select the two vertices giving the smallest two deletion scores. Call them $`A,B`$. The two parents on $`C+A`$ and $`C+B`$ are represented by induction. Choose a single map taking the actual overlap $`C`$ to its canonical image. Composing with the isomorphism from each stored parent gives a minimizing frame on each parent's core. Both required records therefore occur with the same alignment, even when the overlap has automorphisms, or when a stored representative needs global reversal. Pair order can be dropped by exchanging the names $`A,B`$. Equal records still need their diagonal pair.

## Enumerating and scoring the completions

At a core vertex the two parent insertions are forced if their gaps differ. In one shared gap try both orders. This gives a subset of the tied rows in which to put $`B`$ first. The loop from zero using `(mask-ties) & ties` increments the binary counter on the set bits of `ties` in order of increasing bit position, skipping all other positions. It stops after the full mask, including the single iteration when there are no ties. In each tip row insert the other tip in all $`k`$ gaps, including after the final symbol. This is exhaustive because removing either tip must restore the specified parent orders. Every completed row is a cycle on precisely the required labels.

Let $`a,b,c`$ be the scores of the two parents and the common core. Four-sets missing at least one tip contribute $`D=a+b-c`$ by inclusion-exclusion. The remaining $`E=\binom k2`$ sets are indexed by pairs $`i<j`$ in the core. For each pair use the following positive signs.

| Vertex | Positive triple |
|---|---|
| $`i`$ | $`j,A,B`$ |
| $`j`$ | $`i,A,B`$ |
| $`A`$ | $`i,j,B`$ |
| $`B`$ | $`i,j,A`$ |

The four masks in this order are `lo`, `hi`, `x.pos[g]`, `y.pos[h]`. At a core vertex with predecessor indices $`u,v`$ for $`A,B`$, for distinct gaps the other core symbol gives a positive sign exactly when it lies in the cyclic interval $`(v,u]`$. XOR of prefix sets through the two indices gives that interval for $`u>v`$. Complement among incident pairs for $`u<v`$. For equality all signs are positive for $`AB`$ and negative for $`BA`$. Flipping the tied row toggles just its incident signs. At a tip, reading just after the gap of the other tip must encounter $`i`$ before $`j`$. This explains the modular position comparison in `Wing`.

With $`L,H,P,Q`$ denoting the masks, the planar mask is

```math
(L\mathbin{\mathrm{xor}} H)\ \&\ \neg(L\mathbin{\mathrm{xor}}P)\ \&\ (L\mathbin{\mathrm{xor}}Q).
```

These are exactly the alternating signs. Complement within the $`E`$ bits to get the bad mask $`F`$. The score is $`D+|F|`$. At most 36 pair bits are required. Stored parent and parent-deletion scores are below 256. Full scores and signed differences use ordinary integers.

## All pruning in the join

1. Set $`R=T_m-D`$. A negative budget is impossible. At both partial stages of the planar mask calculation, later intersections can only remove bits. Fewer than $`E-R`$ remaining bits rules out the completion. The full mask must satisfy $`|F|\le R`$.
2. Keep just pairs for which the chosen tips could give the smallest two deletions. Write $`M=\max(a,b)`$. For each core label $`i`$, let $`a_i,b_i,c_i`$ be the scores after deleting it from the respective systems and put $`q_i=M-a_i-b_i+c_i`$. In the completed system
   ```math
   d_i=a_i+b_i-c_i+|F|-|F\cap I_i|,
   ```
   where $`I_i`$ consists of incident core pairs. The last difference must be at least $`q_i`$, since $`d_i\ge M`$. Test this directly on survivors. Ties are allowed.
3. Before enumerating orders, reject if any $`q_i>R`$ or $`\sum_i\max(0,q_i)>(k-2)R`$. Each bad pair contributes at most one to any individual difference and exactly one to each of its $`k-2`$ non-endpoints. These are necessary conditions for step 2.

For each survivor the program constructs the actual rows and directly recomputes the score and every deletion score, aborting on disagreement. It then canonicalizes and sorts out equal outputs. The two smallest deletions of every target satisfy all these tests. With the order-4 seed this proves by induction that the emitted classes are exactly those within each cutoff. The order-11 implication requires every case to be run.

## Independent checks

### Direct products of rows

`checker.py` uses strings, restricts cycles to the requested triples, rotates each triple to its least symbol, and compares literally with the two templates. It checks the row alphabets, normalization, strict ordering and scores of the output files. It imports no code from the C++ search.

For a separate search, relabel to fix row 0 increasing and try every cyclic permutation at every other vertex, fixing the first symbol to remove rotations. Each partial assignment marks which four-sets have a row agreeing with each template. Membership in both sets makes a conflict permanent. At orders 4–6 all products are visited. At 7 and 8 prune only when too many conflicts have accumulated, with the following additional symmetry choice at 8.

Choose a root in at most $`\lfloor4T_m/m\rfloor`$ bad sets, which exists by averaging incidences. Among its neighbors choose as label 1 one whose row disagrees with the root's pattern on the largest number of common four-sets, then name the others around the root. All such disagreements are bad sets incident to the root. Thus each later row's disagreement count is at most that of row 1, and the accumulated conflicts incident to 0 cannot exceed the root bound. These are the only extra cuts. Final survivors are literally recounted and their set of normalized representatives must equal the C++ list.

### Unrestricted orbit totals

For each label permutation $`p`$ and global reversal bit $`e`$, consider a vertex orbit of length $`l`$ and one vertex $`v`$ in it. Choosing a row at $`v`$ forces all rows around that orbit. Returning to $`v`$ is consistent exactly when applying $`p^l`$ to its row and reversing if $`el`$ is odd preserves the cycle. Try all $`(m-2)!`$ possible rows there. Multiply the fixed-row counts over vertex orbits, sum over both reversal choices and all permutations, and divide by $`2m!`$. Indeed the sum counts fixed pairs of systems and group elements, and each system orbit contributes the group order by orbit-stabilizer. This calculation uses no class list.

### Exhaustive weighted check of all joins

`mass.py` is another Python test. It uses the same overlap lemma and the parent files, but independently builds **maximum** rooted core images. It tries every compatible pair and scores **all** gap choices without the C++ pruning, including those where the chosen deletions are far from minimal. The two assignments of distinct sides have equal counts by tip exchange, so each unordered off-diagonal calculation counts twice.

For a fixed core row the distance from the other symbol to a tip in the parent cycle orders distinct gaps. For tied gaps a binary variable selects which tip comes first. At the tips the code explicitly inserts the other symbol at every position and restricts the row to each triple. For each pair of core labels it tests the two planar patterns. There is one byte per combination of the two tip positions and all tied-row bits. Multiplication by a sum of powers of $`256^{k^2}`$ copies a block of $`k^2`$ indicator bytes into exactly the selected tied-row assignments. Positive and negative patterns are disjoint. Adding the indicators for all pairs gives the planar count in each byte, at most 28 through order 10. To test a required count $`h=D+E-T_m`$, adding $`128-h`$ to every byte sets its high bit exactly on success. There is no carry since $`0\le D\le 2T_{m-1}`$, $`2T_{m-1}+E<128`$ here, and the final value is at most $`128+T_m<256`$.

For each score, divide the number of successful ordered completions on each canonical core by the order of its automorphism group, then sum. Independently sum over the reported classes $`X`$ at that score the quantities

```math
\frac{r_X(r_X-1)}{|\operatorname{Aut}(X)|},
\qquad r_X=\#\{v:d_v(X)\le T_{m-1}\}.
```

The group includes global reversal. The automorphism order equals the number of frames attaining one fixed normalized image, since those maps form a coset of the stabilizer. To prove the identity, take a fixed representative of $`X`$, choose an ordered pair of distinct qualifying tips, and map its remaining core to the chosen canonical image. There are exactly $`|\operatorname{Aut}(C)|`$ such maps. Two choices give the same labelled completion exactly when related by an automorphism of $`X`$. The action on these choices is free because they specify the full labelling and direction. Dividing by the two automorphism orders gives the claimed equality, also when different choices have different core types.

Every target contributes positive weight since $`r_X\ge2`$. Given complete parent files and valid distinct output classes, equality of these exact rational sums checks completeness for the next order. This test shares the mathematical decomposition. The row-product test is independent of that decomposition.
