# What the Lean check means

[Hultman.lean](Hultman.lean) is self-contained with Lean 4.33.1's Init. From the project root run

```sh
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G lean/run.sh lean/Hultman.lean
systemd-run --user --scope -q -p MemoryMax=6G python3 lean/audit.py
```

The script selects the toolchain recorded in FC. The mathematical correspondence below is a paper argument. Lean verifies the finite numerical evaluation of a recurrence plus elementary arithmetic lemmas. The graph bijections, completeness of enumeration, distance optimality argument and correspondence with the published definitions are outside the formalization.

## Theorem and inputs

`Hultman.checked` is an equality between `allRows 30` and a literal list of 30 groups of four decimal lists. Inputs to the left side contain no certificate or tabulated values. Each group is ordered A264614, A264615, A264616, A264617. Entries start at distance 0. The proof uses `decide +kernel`. The audit script compares the right side directly with the table files, then constructs a false claim at 14 genes by moving one count between the last two unsigned 3-break bins. It requires the kernel tactic to reject that claim as false. The script never changes the original source.

The formal target is the first 30 rows in each distance table. For the rest and the detailed cycle file see [check.py](../check.py). The output of each `#print axioms` command is part of the console replay.

## Dictionary and justification

* The parts of `ps` are the half-lengths of alternating cycles of [Alexeev, Pologova and Alekseyev](https://arxiv.org/pdf/1503.05285v3) §2, repeated according to their multiplicities. For a fixed size $`n`$, the two counts being projected are $`M_n^+(1;c)`$ of §4.1 and $`M_n(1;c)`$ of §3. The signed projections are $`H_k^1(n,d)`$ in §4.3. The unsigned projections make the co-oriented substitution.
* `Both.u` and `Both.s` at a lookup leaf are the auxiliary $`D_1,D_2`$ of [proof.md](../proof.md). The distinguished-part recurrence there is [Kanunnikov and Vassilieva, Theorem 2](https://arxiv.org/abs/1409.4356) at parameters 1 and 2. `contract` takes the first part $`a`$, adds the signed-only same-parity term, the opposite-parity sum `split` over $`1,\ldots,a-2`$, and `merge` over all remaining part occurrences. In `split` the index $`i+1`$ pairs with $`a-2-i`$. Each call removes the selected digits before inserting the replacements.
* `levels n` carries the latest three layers. In building size $`n`$, `fetch` handles a key of weight $`n-1`$ with 0, 1 or 2 ones. These are the only possibilities by (1) in the proof since each input type to `contract` has no ones. Removing them uses (2) once or twice, with the special cases $`D_\alpha((1))=1`$ and $`D_\alpha((1,1))=\alpha`$. Thus every lookup refers to a valid type. The level of weight 0 supplies one empty contribution to the final binomial sum. Level 1 contains no singleton-free types.
* `build` at remaining weight $`r`$ and bound $`a`$ branches on whether to take a part $`b=\min(r,a)`$. Rejecting it lowers the bound to $`b-1`$, taking it lowers the remaining weight by $`b`$ and allows further copies. A zero remainder gives exactly one leaf. A remainder of 1 or bound below 2 with positive remainder gives none. Thus it enumerates every partition without ones exactly once. The sum of the remainder and bound starts at $`2n`$ and decreases strictly on either branch. Initial fuel $`2n+2`$ suffices for the terminal test too. The accumulated parts are prepended, so the smallest is first. A repeated part multiplies $`z`$ by that part times its new occurrence number. `cnt` restarts at one on lowering the part and after an exclusion. This gives exactly $`z(p)`$ of the proof.
* A key is the sum of `digit a` for all parts, i.e. a base-32 multiplicity vector. Each multiplicity is at most 30. At the current fork no remaining part can exceed $`b`$, so the key is at least $`32^{b-1}`$ exactly when a copy is present. `fork` consumes one such copy on that branch. Its total is the sum of both child totals. `tip` applies (3) of the proof to the two matching counts, using $`l`$ for the number of parts. Divisions are exact by double counting.
* `d` accumulates $`\sum\lfloor a/2\rfloor`$. The accumulator `e` is twice $`\sum\lfloor a/3\rfloor`$ plus the number of parts congruent to 2 modulo 3. Its rounded-up half is the 4-break distance. `distance3` and `distance4` verify equivalence with APA (2)–(3) and the widths given the residue decompositions of $`n`$.
* `block` stores one pair of counts at each of the two distances in a single natural number. The first 16 pairs allow 3-break distances 0 through 15. The 4-break pairs follow starting at bit 5120. Each pair uses two 160-bit fields, unsigned first. `sumRows` restores unit cycles by summing $`\binom nm`$ times the contribution of each weight $`m`$, by (2)–(3) and the all-ones case. Each summand and partial sum is nonnegative and bounded in each cell by the final row mass, at most $`2^{29}29!<2^{160}`$ by `capacity` and monotonicity. Thus no carries occur between cells. `unpack` extracts the indicated digits with exactly the required row widths.
