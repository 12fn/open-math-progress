# A smaller finite certificate for the twisted minimum

The entrywise identities in the report would involve 15,625² and 46,656² matrix entries. The two final theorems only need a lower bound on twisted walks and witnesses meeting that bound. This certificate proves those two facts separately. It also yields the asserted periods of the minimum from t = 4 onwards.

## A walk either hits a selected state or pays a higher average

Write s → b for one legal column of cost m. A potential F gives a per-edge inequality

    F(b) + a ≤ F(s) + u m.

After t columns of total cost w the intermediate values cancel. We require this inequality on all edges whose source lies outside a selected set S. For k=2 the pair (u,a) is (7,37). For k=3 it is (3,20).

The proof in [Bounds.lean](Bounds.lean) handles the twisted endpoint carefully. If a walk hits S, split it there, rotate the prefix by one row and append it to the suffix. The new twisted walk starts at that selected state, with the original length and cost. Otherwise

    F(ρs) + a t ≤ F(s) + u w.

If u w < a t, the potential has strictly decreased. Rotate the entire walk and try again. Strong induction on F(s) proves that this descent cannot continue indefinitely. This argument requires no rotation invariance of the potential. If u w ≥ a t, integrality gives the desired bound for t ≥ 4 by `outside2` or `outside3`.

The sets S are the row rotations and colour permutations of the following representatives. The digits are Lean's row codes, with row 0 on the left.

| k | Representatives | Distinct states in S |
|---|---|---:|
| 2 | 444202, 014102 | 24 |
| 3 | 325140, 524130, 325100, 251400, 314210, 554130, 524100, 415210 | 240 |

The counts are descriptive. The proofs use the lists in [Roots2.lean](generated/Roots2.lean) and [Roots3.lean](generated/Roots3.lean), including duplicates. They check inverse colour maps on every local cell. Row shifts preserve the cyclic vertical boundary and commute with ρ. Theorems `mapWalk` and `orbit_ok` therefore reduce all of S to the displayed representatives. Reflections are unnecessary.

For discovery, one can contract states into symmetry orbits, look for negative cycles with costs u m − a, remove an orbit on such a cycle and repeat until a potential exists. The selected orbits and the supplied inequalities suffice regardless of how they were found.

## Walks through a representative

Fix a representative s. A table Fᵣ assigns each state a potential depending on a time index r. For every edge x → y of cost m the certificate checks

    F_next(r)(y) + a ≤ Fᵣ(x) + u m.

The lemma `telescope` sums this inequality. A test at s in phase zero gives an upper bound on the starting potential, and tests at ρs give lower bounds on the final potentials.

* For k=2 the phase is t mod 8, u = 4 and a = 21. The starting potential is at most 12. In phases 0 through 7 the final potential is at least 12 plus, respectively, 4, 3, 2, 5, 4, 3, 2, 1. These increments equal 4 f₂(t) − 21t for t ≥ 4.
* For k=3 the phase sequence starts at 0, traverses 1, 2, 3 and then cycles through 4, 5, 6, 7, 8, 9. Here u = 1 and a = 6. The starting potential is 0. The final lower bounds on the cycle are 3, 0, 3, 0, 3, 6. In particular length 3 and length 9 are distinguished, so the exceptional weight at length 3 cannot undercut the lower bound at length 9.

Theorems `via2` and `via3` carry out the arithmetic for all t ≥ 4. Each `Anchor` module assembles one family's phase inequalities and endpoint tests. Theorems `large2` and `large3` combine these with the outside potential. There are 1 + 2 × 8 and 1 + 8 × 10 tables respectively.

## Kernel computation

The key operation in [Pack.lean](Pack.lean) is simultaneous propagation from all horizontal states for a fixed vertical starting state. In a natural number, one bit at position

    W × (s₀ + q s₁ + … + q⁵ s₅) + j

represents state s and index j, with q = k+3 and 0 ≤ j < W. There is one such number per current vertical digit. For a local cell (a,b,c,d), horizontal digit a changes to b and vertical digit c to d. The code shifts away the position contribution of a, masks to keep the zero digit, and shifts in b and u times the cost. It takes the bitwise union over local cells leading to d. Six successive layers followed by selection of the original vertical digit close the inner cycle. `layer_bit` and `sweep_bit` prove that every required output bit is present. This direction is sufficient for ruling out low-cost walks.

[Pot.lean](Pot.lean) defines `level` as the first set bit of a state's block. A guard guarantees a bit by index P. The input includes the potential bit for each relevant source. For the outside check it removes the blocks of S, using injectivity of the state encoding. The block width satisfies W > P + 12u. Thus even the most expensive column cannot overflow from a potential bit. The check requires all propagated indices to be at least a and the bits shifted down by a to be included in the destination table. `check_sound` proves exactly the inequality used above. No claim about shortest-path optimality of the supplied potentials is needed.

| Check | W | P | u | a | Vertical starts × tables |
|---|---:|---:|---:|---:|---:|
| Outside, k=2 | 100 | 15 | 7 | 37 | 5 × 1 |
| Representative, k=2 | 100 | 51 | 4 | 21 | 5 × 16 |
| Outside, k=3 | 42 | 5 | 3 | 20 | 6 × 1 |
| Representative, k=3 | 19 | 6 | 1 | 6 | 6 × 80 |

In total 571 propagation checks run by `decide +kernel`. The 98 tables occupy 12,429,905 bytes before compression. [tables.txt](tables.txt) stores one zlib-compressed, base64-encoded little-endian natural number per line, with its name. [Blob.lean](Blob.lean) elaborates each decoded file to a natural numeral. The kernel checks the propositions involving these numerals. File contents, decoding and the untrusted generators supply no proof principles.

## Short lengths and upper bounds

[Small.lean](Small.lean) processes indices i = 0,…,6t−1 in order for t = 2,3. Between indices it keeps one outer state and t pending inner states, one per residue modulo t. The next cell updates the outer state and inner slot i mod t. The initial state must recur after all 6t cells. A batch preserves the starting-state index in a separate coordinate. To detect weight below h, the computation seeds all initial offsets 0,…,h−1 and rejects any return at accumulated index h−1. A walk of weight w < h would hit this bit from offset h−1−w. The proof `small_sound` shows that a graph labelling of that weight forces a rejected bit. The four `Short` proofs cover all starts in 57 batches.

[Upper.lean](Upper.lean) supplies horizontal outputs and inner boundary states explicitly. [Pump.lean](Pump.lean) checks these sequences with `runOK` and `price`. For t=2,3 a single twisted walk suffices. For each t in 4,…,4+p−1, a twisted walk and a return walk have the same initial state. Prefixing the return walk increases length by p and weight by c, with (p,c) = (8,42) or (6,36). The theorem `pump` iterates this construction and the two formula recurrences are checked by arithmetic in Lean.

## Reproducing the data

The optional command `./generate/verify` uses GCC, G++ with C++17, Python 3 and a little-endian Linux host. It computes sparse edges via [edges.c](generate/edges.c), adapted from the local referee implementation [rtmb.c](../audit/rtmb.c). It uses repeated edge relaxations for potentials, recovers walks by tracing predecessors and restores their inner boundary digits. It compares the regenerated tables after decompression, all generated proof modules and the explicit upper witnesses against the distributed files. The Lean rebuild is independent of this command.
