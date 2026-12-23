# The maximum for Sort_LS_17_71_12 is 53

**Theorem.** Put a permutation of the integers 0 through 16 on wires 0 through 16, in that order of wires. Execute the following pairs left to right, one row after another. A pair $`(a,b)`$ replaces its entries by their minimum and maximum in that order. Charge one swap precisely when the first entry was greater. The maximum total charge is **53**.

The first two columns below give the network in [Dobbelaere's row N17L71D12](https://bertdobbelaere.github.io/sorting_networks_avgswaps.html#N17L71D12). The final column gives the swap bits for the witness below. A 1 denotes a swap. Pairs in a row are disjoint, so the sequential order within the row has no effect on the number of swaps.

```text
 1  (0,9) (1,11) (2,10) (3,13) (4,12) (6,14) (7,15) (8,16)   11111111
 2  (0,5) (1,7) (2,6) (4,8) (10,16) (11,15)                  111111
 3  (0,3) (1,4) (5,14) (6,8) (7,9) (13,16)                   011101
 4  (0,2) (3,7) (5,12) (9,14) (10,13)                        11110
 5  (0,1) (2,4) (3,6) (5,10) (7,11) (9,13) (12,15) (14,16)   11111110
 6  (1,3) (7,10) (8,11) (9,12) (13,15)                       11011
 7  (4,8) (5,7) (6,9) (10,13) (12,14) (15,16)                100000
 8  (2,5) (4,7) (8,12) (11,14)                                1111
 9  (1,2) (3,5) (4,6) (7,9) (8,10) (11,13) (14,15)           1101111
10  (2,3) (5,7) (6,8) (9,11) (10,12) (13,14)                 011101
11  (3,4) (5,6) (7,8) (9,10) (11,12)                         11100
12  (4,5) (6,7) (8,9) (10,11) (12,13)                        01010
```

### Attainment

Use the following permutation, in wire order.

```text
14 7 11 16 3 12 9 5 1 13 10 6 2 15 8 4 0
```

Direct comparison gives the right column above, with
$`8+6+4+4+7+4+1+4+6+4+3+2=53`$ ones. The standalone checker replays each bit. Lean also evaluates the original integer comparisons and verifies bijectivity.

### Reducing the upper bound to local inequalities

Let $`I=\{0,\ldots,16\}`$. For $`S\subseteq I`$, run the network on binary inputs with zero on $`S`$ and one elsewhere. Let $`F(S)`$ be the set of **comparator indices** that see $`(1,0)`$ in this run. Index occurrences separately even if they compare the same wires. For a single insertion define

```math
w(S,S\cup\{i\})=\big|F(S\cup\{i\})\setminus F(S)\big|,
\qquad i\notin S.
```

The direction of this difference is essential. Taking the difference of the two cardinalities would also subtract flags that disappeared.

Fix a permutation $`p`$ and put $`S_r=\{j:p(j)<r\}`$, for $`0\le r\le17`$. Each step adds exactly the position of rank $`r`$. The binary run for $`S_r`$ equals the original run thresholded by $`x\mapsto [x\ge r]`$ at **every** stage. This holds initially and is preserved by a comparator because that nondecreasing map commutes with both minimum and maximum.

Consider one comparison with original inputs $`u,v`$ just before it executes. Its flag belongs to $`F(S_r)`$ exactly if $`v<r\le u`$. Thus it is present at threshold $`r+1`$ and absent at threshold $`r`$ exactly if $`v=r<u`$. A swap contributes once, at the rank of its smaller key. A comparison without a swap never contributes. Summing proves

```math
\mathrm{swaps}(p)=\sum_{r=0}^{16}w(S_r,S_{r+1}).
```

This per-rank count of swaps is not new: Bendkule, [aiXiv 2612.03872v2](https://aixiv.online/abs/2612.03872), §2.1, uses it in three-valued form (keys below, equal to and above a given rank) to compute the average number of swaps. What is added here is the maximisation over chains of subsets and the certificate. The argument does not require that the network sort correctly. In particular, testing sorting on binary inputs alone would not establish the theorem.

### The certificate

Identify $`S`$ with the integer $`m(S)=\sum_{i\in S}2^i`$. Byte $`m(S)`$, counting from byte zero of [potential.bin](cert/potential.bin), is an unsigned integer $`P(S)`$. The following are the finite conditions checked by [check.py](check.py).

* There are exactly $`2^{17}=131072`$ entries. The first is 0 and the last is 53.
* For every $`S\subseteq I`$ and $`i\notin S`$,
  ```math
  P(S)+w(S,S\cup\{i\})\le P(S\cup\{i\}).
  ```

The checker builds one flag set per binary input, then visits each target mask and removes each of its set bits in turn. The resulting source mask is smaller, so its flag set is already available. This visits every directed insertion exactly once, giving $`17\cdot2^{16}=1114112`$ inequalities. Flag sets are Python integers, with one bit per comparator. The computation of $`w`$ uses the population count of the target flags AND the complement of the source flags. The target masks off every bit beyond the finite trace.

The checks pass. Adding the inequalities along the chain of any permutation cancels intermediate potentials, giving $`\mathrm{swaps}(p)\le P(I)-P(\varnothing)=53`$. Together with attainment, this proves the claim. A separate [Lean proof](lean/Result.lean) verifies a slightly different sufficient condition, bounding **every** potential by 53. It proves the entire implication from checked inequalities to the stated maximum.

### How the certificate was found

Every maximal chain from the empty set to $`I`$ gives a permutation by assigning successive ranks to the positions as they enter. Hence one may compute the longest path ending at each target $`T`$ by taking the maximum of $`P(T\setminus\{i\})+w(T\setminus\{i\},T)`$ over $`i\in T`$, starting at zero. Each path has one of these last edges. Storing maximizing choices allows backtracking.

[search.py](search.py) computes an edge cost by following one distinguished key, keeping a mask of the keys smaller than it and treating all others as larger. The three classes remain correct after every comparison because collapsing ranks to the three ordered classes commutes with minimum and maximum. Each swap of the distinguished key from the second wire to the first contributes one to its cost. The checkers use the two-threshold identity instead. Neither the recurrence nor the correctness of the search program is needed to trust the stored certificate.
