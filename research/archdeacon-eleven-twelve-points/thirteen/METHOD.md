# The 13-point search: why nothing is missed

The score $`b(X)`$ is the number of four-sets whose four restricted cyclic orders do not alternate in orientation. At the vertices of an increasing four-set, the two planar patterns have signs $`(+,-,+,-)`$ and $`(-,+,-,+)`$ relative to the increasing triples. Relabelling and simultaneous reversal preserve the test. The program uses this equivalence for classes and includes every cyclic order at each vertex.

## Deletion cutoffs

Each bad four-set survives $`m-4`$ one-point deletions. With $`d_i=b(X-i)`$, we have $`\sum_i d_i=(m-4)b(X)`$. Suppose every order-$`m-1`$ score is at least $`L`$. If at most one deletion is at most $`t`$, the sum is at least $`L+(m-1)(t+1)`$. A cutoff $`T`$ at order $`m`$ therefore guarantees two deletions through $`t`$ whenever this lower bound exceeds $`(m-4)T`$.

The established minima through order 10 are 0, 1, 3, 9, 18, 36 and 60 starting at order 4. The order-11 run re-establishes minimum 100 and the order-12 lower bound 150 follows from $`12\cdot100/8`$. The order-4 seed tries all 16 assignments and keeps all three classes. The lower-order run uses the following certified chain.

| Target order | Target cutoff $`T`$ | Parent cutoff $`t`$ | Parent minimum $`L`$ | Allowed sum | Sum if at most one qualifies |
|---:|---:|---:|---:|---:|---:|
| 5 | 1 | 1 | 0 | 1 | 8 |
| 6 | 5 | 1 | 1 | 10 | 11 |
| 7 | 11 | 5 | 3 | 33 | 39 |
| 8 | 22 | 11 | 9 | 88 | 93 |
| 9 | 39 | 22 | 18 | 195 | 202 |
| 10 | 65 | 39 | 36 | 390 | 396 |
| 11 | 102 | 65 | 60 | 714 | 720 |
| 12 | 154 | 102 | 100 | 1232 | 1233 |
| 13 | 223 | 154 | 150 | 2007 | 2010 |
| 13 | 224 | 155 | 150 | 2016 | 2022 |

The original low cutoffs are sufficient for their original target scores. At order 5, a parent cutoff of 0 gives the sum bound 4 against the allowed 1. At orders 6, 7 and 8, the original cutoffs 4, 10 and 21 give sum bounds 11, 33 and 86 against allowed sums 8, 30 and 84. Widening order 8 to 22 requires wider cutoffs at orders 6 and 7.

In particular, $`18+8\cdot22=194`$ does not certify the inherited order-8 cutoff 21 for the order-9 cutoff 39. We rebuilt through order 10 with the wider cutoffs. The rebuilt order-10 list is byte-for-byte identical to the one used for 11 points in the folder above. That is a consistency test between two of our own runs, not outside confirmation.

For ordinary simple drawings of $`K_m`$ with odd $`m`$, crossing parity is $`\binom m4\bmod2`$. One way to see the invariant is to deform edge arcs between general-position drawings. A tangency creates or removes two intersections, and an edge passing another vertex changes the independent crossing count by $`m-3`$ modulo two. Evaluation on the convex drawing gives the stated parity. In a simple drawing the score equals its crossing count. For simple drawings the parity would reduce 39 to 38 at order 9 because $`\binom94=126`$, which makes the parent cutoff 21 sufficient there. At order 13 it would reduce 224 to 223 because $`\binom{13}4=715`$. An abstract rotation system need not come from a simple drawing, so this deduction needs an additional realizability hypothesis. The explicit order-13 plant printed by `./audit parity lower/9.txt` has even score 232. At 224 the bound with parent cutoff 154 is only $`150+12\cdot155=2010`$, while the deletion sum can be 2016. Thus the main run with parent cutoff 154 is exhaustive through 223 and covers all score-224 systems whose second smallest deletion score is at most 154.

A complete score-224 search can cover the remaining case by requiring the second smallest deletion score to be 155. The wider chain uses the same lower cutoffs through order 8 and the following replacements.

| Target order | Target cutoff | Parent cutoff | Allowed sum | Sum if at most one qualifies |
|---:|---:|---:|---:|---:|
| 9 | 40 | 22 | 200 | 202 |
| 10 | 66 | 40 | 396 | 405 |
| 11 | 103 | 66 | 721 | 730 |
| 12 | 155 | 103 | 1240 | 1244 |
| 13 | 224 | 155 | 2016 | 2022 |

The supplementary order-12 join emits just score-155 classes with an even-scoring five-set. The supplementary order-13 join pairs flags from both order-12 tables in each bucket and visits only unordered pairs with at least one score-155 side. Every proposed counterexample in this case scores exactly 224. If the two order-13 searches finish, their canonical class lists cover every score through 224.

## Canonicalization and join

The core method follows the [11-point derivation](../METHOD.md). Fix a root, a first neighbor, and a global direction. The root's cycle determines the relabelling of every remaining vertex. Rotate each resulting row to its least label and keep the lexicographically least image over all frames. When taking flags from a parent, retain *all* frames that attain the core minimum and carry the parent into each of them. A core and flag specify the tip cycle and insertion gap at every core vertex. This allows both parent isomorphisms to use the same alignment, even when the core has symmetries. The join includes diagonal pairs.

Given parents of scores $`a,b`$ and a common core of score $`c`$, four-sets missing at least one of the two tips contribute $`D=a+b-c`$. The remaining $`\binom{k}{2}`$ four-sets, where $`k=m-2`$, each contain a core pair and both tips. The join chooses independently among both orders at every shared insertion gap and among all $`k`$ gaps in each tip cycle. It uses 64-bit masks for the at most 55 core pairs. If $`L,H,P,Q`$ are the four masks of positive triple signs, the planar mask is $`(L\mathbin{\mathrm{xor}}H)\mathbin{\&}\neg(L\mathbin{\mathrm{xor}}P)\mathbin{\&}(L\mathbin{\mathrm{xor}}Q)`$.

Let $`F`$ be the complementary bad mask. Each completion has score $`D+|F|`$. If $`a_i,b_i,c_i`$ are the scores after deleting a core vertex $`i`$ from the three inputs, its deletion score in the completion is $`a_i+b_i-c_i+|F|-|F\cap I_i|`$, with $`I_i`$ the core pairs incident to $`i`$. The join retains completions where these deletion scores are all at least $`\max(a,b)`$. Ties are allowed. This retains the pair of smallest deletions of every eligible target. It also yields the individual and summed necessary budget tests used before enumerating insertion choices.

At order 13 the implementation can fix the two tip gaps before assigning shared-gap order bits. For those fixed gaps, opposite signs at the tips are necessary. A planar pair then fixes the sign at both core endpoints, which either agrees with a forced insertion order or prescribes that endpoint's shared-gap bit. The recursion discards a branch only when too few eligible planar pairs remain. Before recursion, forced bad pairs incident to each vertex can also be checked against its deletion budget. This enumerates the same completions as the shared-gap-first loop.

## Files and coverage

Packed canonical rows omit row 0 and each other row's first symbol because those entries are forced. The remaining labels use four bits each. A table record prefixes the score to the packed rows. A flag stores the canonical core, its hash, insertion gaps and tip cycle (four bits each), the parent score and its deletion scores. Hashes only select buckets. Full keys decide equality. The join accounts for the expected triangular number of side pairs independently for each core, excluding exactly the low/low triangle in the supplementary run.

Each of the 512 buckets is processed as a unit. The prep files are independently committed chunks of input systems, with indexed segments placed into core buckets. Join output is committed a core bucket at a time with canonical hits assigned to class buckets. Deduplication reads one class bucket at a time and records its exact row count, hash and histogram. A checkpoint is published by rename after its data file closes. Interrupted jobs redo the first uncommitted unit. Each segment checksum is verified when read. Final audit scripts check all expected checkpoint IDs, reconcile the stage counts and independently rescore exported hits.

## Reducing the score-155 supplement with five-set parity

A score-224 system on 13 vertices contains an even-scoring five-set $`Y`$. The sum of the scores of all five-sets equals $`9\cdot224`$, whereas 1,287 odd terms would have odd sum.

Suppose the second smallest deletion score is 155. If the smallest is $`r\le154`$, the other twelve deletion scores have total excess $`2016-r-12\cdot155=156-r\le6`$ over 155, using the order-12 minimum 150. At least six of those deletions score exactly 155. At least one deletes a label outside $`Y`$ and preserves its even score. Join this deletion with the unique minimum deletion. If the smallest score is 155, the total excess over thirteen copies of 155 is one. Twelve deletions score exactly 155 and at least seven preserve $`Y`$. Choose two of these. In both cases the chosen deletions have the two smallest scores. The supplementary search therefore needs only the score-155 classes containing an even-scoring five-set. It joins these with the original order-12 classes through 154 and with each other.

The score-155 join can compute the parity filter directly from the bad mask of its completion. If either order-11 parent contains an even-scoring five-set, the completion retains it. Otherwise every five-set missing a tip is odd. For a five-set consisting of tips $`A,B`$ and a core triple $`i,j,l`$, its parity is the XOR of $`F_{ij},F_{il},F_{jl}`$ and the bad indicators of $`\{i,j,l,A\}`$ and $`\{i,j,l,B\}`$. It suffices to check the triples containing core vertex 0. For any remaining triple the six-set obtained by adjoining vertex 0 contains six five-sets whose scores sum to an even number, since each four-set occurs twice. Five known odd scores force the sixth score odd. The implementation compares all the root triangles at once with a bit mask and directly checks every emitted parity violation and periodic discarded completions. If a pre-pass certifies both order-11 input tables, the join can omit checking their parity again on every flag.

## Commands

Here `n11.txt` is the list of 11-point systems scoring at most 102, written by [the 11-point program](../eleven/s102.cpp). The compute commands were invoked with `systemd-run --user --scope -q -p MemoryMax=12G nice -n 10`, `TMPDIR="$PWD/tmp"` and `OMP_THREAD_LIMIT=8`.

```bash
g++ -std=c++20 -O3 -march=native -fopenmp -Wall -Wextra search.cpp -lzstd -o search
g++ -std=c++20 -O3 -march=native -Wall -Wextra audit.cpp -o audit
./search lower lower
./search prepare 11 lower/10.txt flags11 65 text
./search join 11 flags11 hits11 102
./search dedup 11 hits11 table11
./search reference 11 table11 n11.txt
./search prepare 12 n11.txt flags12 102 text
./search join 12 flags12 hits12 154
./search dedup 12 hits12 table12
python3 verify.py flags11 hits11 table11 logs/buckets11.csv all
python3 verify.py flags12 hits12 table12 logs/buckets12.csv all
./audit parity lower/9.txt
./audit sample table12 n11.txt 20000 131122
./audit plants table12 plants.txt 131300
./search plants plants.txt
./search prepare 13 table12 flags13 154 packed
read -r -a ids <<< "$(./search sample-ids 16 131225)"
./search join 13 flags13 samplehits13 225 "${ids[@]}"
./search dedup 13 samplehits13 sampletable13 "${ids[@]}"
python3 verify.py flags13 samplehits13 sampletable13 logs/sample-buckets13.csv "${ids[*]}"
./search join 13 flags13 hits13 224
./search dedup 13 hits13 table13
python3 verify.py flags13 hits13 table13 logs/buckets13.csv all
./search export 13 table13 > hits-through-154.txt
./audit hits hits-through-154.txt
./search lower lower-wide wide
./search prepare 11 lower-wide/10.txt flags11wide 66 text
./search delta 11 flags11wide hits11wide 103 103 0 -
./search dedup 11 hits11wide table11wide
python3 verify.py flags11wide hits11wide table11wide logs/buckets11wide.csv all
./search prepare 12 table11wide flags12wide 103 packed
parity_mode=2
if ./search odd-fives 11 table11 && ./search odd-fives 11 table11wide; then
    parity_mode=1
fi
./search parity-join 12 flags12 hits12wide 155 155 0 flags12wide "$parity_mode"
./search dedup 12 hits12wide table12wide
python3 verify.py flags12 hits12wide table12wide logs/buckets12wide.csv all flags12wide
./search prepare 13 table12wide flags13wide 155 packed
./search delta 13 flags13 hits13wide 224 224 155 flags13wide
./search dedup 13 hits13wide table13wide
python3 verify.py flags13 hits13wide table13wide logs/buckets13wide.csv all flags13wide
./search export 13 table13wide > hits-with-155.txt
./audit hits hits-with-155.txt
python3 audit155.py
```

The last two `audit hits` calls read empty lists, so they are not evidence of anything.
