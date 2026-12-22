SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections, including both major ones, have been applied since. `EXTENSION.md` and the parts of `proof.md` it uses are now `three-distances-explicit.md`: sections 1 to 6 of the extension became sections 2 and 4 to 8. Line numbers refer to the draft. The referee's three programs are in `checks/referee/`, and `replay.sh` is now `checks/referee/run.sh`. The logs and the author's programs `threshold.py` and `cover.cpp` were working files and are not published here. Words in square brackets replace internal names or long replacement texts. The referee is an AI agent (OpenAI Codex, in a separate session).*

# Referee report on EXTENSION.md

**The claimed threshold of 1,700,000 survives.** The general proof needs two repairs concerning collections. The definition permits extra equal pairs on a literal reading, and the proof of Lemma 2 assumes a spare letter where it has not proved one exists. Both repairs are local. They preserve the inequalities, all numerical witnesses and the conclusion. I also found a boundary case in the use of the cutting rule and a limitation in the separate search reported in §5.

I used the refereed results of the parent proof as allowed. Line numbers below refer to the extension unless a program is named. My independent C++ checks and their logs are in this directory. No program [of the authors] is called by them.

## Ranked findings and exact edits

### 1. Major — exclude equal pairs in the definition, line 46

The phrase “contain every ordered pair of different letters exactly once” alone does not fix the total length. I checked a counterexample to that implication. The [given] strong word in `strong.txt` has the distinct window $`(0,18,1,3,2,25)`$ starting at index 1. It contains all 729 pairs at every lag, including the 27 equal pairs. Under the weak reading it realizes the minimum of one circle on 27 letters.

This matters even under the numerical hypotheses of Lemma 3(a). Take $`D=243`$, $`m=6075`$, $`r=27`$. Then $`c=C(r)=k=1`$ and $`243\ge26`$. Using that strong word for the small group would add 27 positions and 27 equal pairs per lag. The switches preserve them. The ordinary $`B_{27}`$ works. The theorem uses only ordinary seeds and exact coverage throughout.

Replace the first sentence of line 46 with

[Replacement text, applied.]

Insert immediately before the proof-ending square on line 82

[Replacement text, applied.]

### 2. Major — the spare letter in Lemma 2, lines 52–56

The first assertion concerns unrestricted minima under the corrected definition. The induction about collections built from the stated seeds cannot supply $`6C(g)+1\le g`$ for arbitrary finite $`C(g)`$ at $`g\ge17`$. Disjoint chosen letter sets give only $`6C(g)\le g`$. Sizes 2 through 16 are allowed too. In particular one cannot assume slack at 6 or 12 from disjointness. The table never needs a collection of size 2 through 16, but the lemma as stated deserves a proof. The parity of the full groups resolves both issues.

Replace the proof on lines 52–56 with

[Replacement text, applied.]

This proves the stronger estimate for any such step. The empty collections at 0 and 1 cause no difficulty. For $`2\le g\le5`$ a required nonempty collection has no possible distinct window. For $`6\le g\le16`$ the proof works conditionally on existence without making any existence claim.

### 3. Minor proof boundary — a six-letter component, lines 46 and 80

The parent's cutting rule is stated for circles longer than six. The definition allows length exactly six. This is immaterial for the table, but a direct citation for arbitrary input collections needs one sentence. Insert before “Fast blocks” on line 80

[Replacement text, applied.]

### 4. Implementation hazard — two different permutations at 25, lines 70 and 80

The references to the parent identify the correct choice. The order-25 row of `params.txt` uses $`T^2+T+2`$ and directions $`(1,22,10,24,8,18)`$. The parent uses $`T^2-2`$ and $`(0,1,2,3,4,5)`$. Interpreting the parameter-file permutation literally in the parent codes with the parent directions gives only **325 of 625** possible outputs for the fast comparison $`(0,3)`$ in my negative control. Also, the 24 extra windows have to be prepared before joining. Replace “Join them by the permutation $`P_{25}`$.” on line 80 with

[Replacement text, applied.]

For the endpoint $`r=m`$, replace the sentence on line 70 beginning “In a group of size” with

[Replacement text, applied.]

### 5. Verification scope — “exact search over all splits”, line 105

`cover.cpp` lines 9–10 put the smaller size first. The second inequality of Lemma 3(b) depends on order. For example, at $`n=1,703,063`$, $`D=2825`$, the table gives $`c=36`$ and costs 1 and 308 for sizes 243 and 7,820 respectively. The available $`k_1k_2-A`$ is 1635, and the full-group penalty is 315. The second penalty is 2763 with 243 first and zero in reverse order. This search skips a valid witness. Another split could still cover the same order. The main `threshold.py` fallback ranges over both orders.

I independently verified both reported ranges and the negative boundary. At 1,697,375 the only candidate with finite full-group bound is $`D=2825`$, giving sum 2375. There is no case (a). Of 2,376 ordered splits only $`(674,1701)`$ and its reverse pass the individual constraints. Both fail since $`1768<888+35\cdot26=1798`$. All orders from 1,697,376 through the start of the main range pass. Replace the first bullet of §5 with

[Replacement text, applied with small changes of wording.]

### 6. Reporting — the scope and arithmetic of §4, lines 86–92

`threshold.py` lines 7–11 fill product capacities only through $`\lfloor4,000,000/17\rfloor`$ apart from seed initialization. This suffices. For example $`25^4=390625`$ is a product beyond that loop. The proof comparisons use integers, but line 64 prints a floating-point ratio and the script also times itself. The restriction to factors at least 25 in $`\mathcal V`$ should be explicit. Replace lines 86–90 with

[Replacement text, applied with small changes of wording.]

## Verdicts and checks

### Lemma 1 — sound

The changes to $`(u,v)`$ and $`(U,V)`$ are invertible since the two underlying directions in each chart differ and both scale factors are nonzero. Expanding gives the two middle-form identities. A piecewise multiplication fixes zero and permutes the two nonzero square classes if its two multipliers have the same nonzero character. This is equivalent to their product being a nonzero square. At fixed $`U`$, eliminating $`u`$ gives the two slopes $`a+\kappa,b+\kappa`$ for $`V`$.

Here is my check of all crossing comparisons, suppressing additive constants.

| Fixed form | Output | Dependence on the free variable |
|---|---|---|
| $`u`$ | $`U`$ | $`\beta v`$ |
| $`u+v`$ | $`U`$ | $`(\beta-\alpha)v`$ |
| $`u+v`$ | $`U+V`$ | $`h(v)-\delta v`$, slopes $`a,b`$ |
| $`v`$ | $`U`$ | $`\alpha u`$ |
| $`v`$ | $`U+V`$ | $`(\alpha+\gamma)u`$ |
| $`v`$ | $`V`$ | $`\gamma u`$ |

Each is a permutation. This proves exactly the six bijections, with the cycle property separately tested.

[joins.hpp](../checks/referee/joins.hpp) and [joins.cpp](../checks/referee/joins.cpp) read only parameter data, the displayed list and the parent's fast table. I checked primality of the characteristics, used polynomial multiplication and monic reduction on base-$`p`$ coefficients, and found a multiplicative inverse for every nonzero residue. This certifies the quotient fields. I enumerated squares directly, verified the hypotheses and identities, inverted the output chart by enumeration, traced the orbit from zero including its return, and counted the preimages of each output of each comparison. All 71 rows passed. The 67 required orders exactly match the text, with 2,229,523 states and 13,377,138 crossing comparisons. See `joins.log`.

### Products and direction assignment — sound

Fix **one** factorization attaining $`N(t)`$ before assigning any directions. The maximum exists because all factors are at least 17. In every factor the six prescribed finite slopes are distinct. With $`b`$ groups, $`q_i+1-6\ge b-6`$ leaves room to extend that injection, including infinity if needed. No compatibility between different factorizations is used. The letters of any previously constructed collection can be renamed. For example $`6561=27\cdot243=81^2`$ gives capacities 28 and 82. Use the latter for 33 groups.

Given two different group names and one point label in each, we recover the state component by component, including when a direction is infinity. The counter adds one in cycle ranks with radices $`q_i^2`$, so has length $`t^2`$ even for repeated factors. Given the two crossing labels, decode from the least significant digit. The first advances. Thereafter the decoded lower digits determine the carry exactly. Use the factor's crossing bijection on an advance and the ordinary two-direction inverse otherwise. This includes total wraparound and requires no identification of fields. I also enumerated all six maps on the products $`25\cdot27`$, $`27\cdot25`$, $`17\cdot19`$, $`27\cdot243`$ and $`81^2`$.

### Lemma 2 — sound with findings 1 and 2

The ordinary circles with distinct windows for 17 through 33 and odd multiples of 243 are precisely the parent §1 inputs. For each of the 17 rows I developed the word, counted all three lags, checked both windows at 0 and $`w`$, and found two disjoint windows with twelve distinct letters. The latter pair can be different from the former pair. In Lemma 2 the starts 0 and $`w`$ are separated by at least 17 in both cyclic directions. The retained window lies wholly inside one segment after the first cut, regardless of shared letters. The six full groups are fixed across states. Deleting other points preserves unique blocks for surviving cross pairs. The join therefore has the hypotheses of the parent's §2 proof with the extension's counter. Finding 2 supplies the missing general argument for the group windows.

### Lemma 3(a) and (b) — sound with the coverage convention and cut clarification above

**Placement.** Since $`c\ge1`$, the inequalities force $`k>0`$ or both $`k_i>0`$. In (a) each of the $`k`$ complete cut fibres lies in $`D`$ blocks, and the first $`C(r)`$ choices cannot collide. A fixed full-group fibre lies in exactly $`k`$ good blocks. Before any full-group choice at most
```math
25c+C(r)-1+(c-1)k
```
blocks are used or forbidden. The hypothesis makes this at most $`kD-1`$.

In (b) the good blocks are a $`k_1`$ by $`k_2`$ grid. Distinct rows serve group 1. When placing a circle of group 2, at most $`A-1+\max(0,c_2-1)k_1`$ blocks are unavailable by the union bound, since each earlier fibre in that group excludes exactly $`k_1`$ grid entries. For a fixed fibre of any full group, no two good blocks through it can repeat either a row or a column, by uniqueness for two fibres. The corresponding bound is $`A-1+(c-1)\min(k_1,k_2)`$. Each is at most $`k_1k_2-1`$, including equality in the respective hypothesis. This justifies the stated order and explains the asymmetry. Decreasing any input circle count only eases the conditions.

**Simultaneous requests.** For each group there is one partial bijection. The ordered six-tuples of source letters are disjoint and their [receiving] tuples are disjoint because the assigned fibres differ within that group. Extend on the remaining letters once for the entire group. Shared letters elsewhere on the circles merely inherit that same naming. Only the chosen six letters of an internal circle need lie in the [receiving] fibre. Parent §3 allows the rest outside the selected fibres. A partial fibre participates in ordinary restricted blocks and in the group collection, never as any fibre of an attachment block.

**Fast blocks and connectivity.** Keep all 26 formal fibre slots to define the fast design, even with only 24 or 25 nonempty fibres. Delete missing points afterwards. Each fast block has 24 to 26 points. The count $`24-6-1=17`$ leaves enough full groups for six fast directions. The [receiving group] can be a specified slow group at infinity. Fast and slow lists are still disjoint. Directions can change among slow blocks because a pair first fixes its slow block and only then its fast block. Point labels stay fixed.

In block zero the twelve different letters allow both requests at every surviving size. In an attachment all 625 fast blocks are full. The other 24 requests occupy distinct nonzero blocks and require the parent's equality-pattern test, since their directions can overlap the fast list. I independently matched all 24 patterns, checked all six switch pair lists on actual direction-label pairs, and traversed the segments in the order given by the old successor **after** the switch permutation. Each traversal used all 25 segments once. The fast join precedes this operation. All 24 marked windows survive in distinct fast segments. Their middle cuts are at least six steps apart cyclically since the six-position windows are disjoint. Block zero has no marked attachment cut. Its saved window is intact even when the infinity group occurs in that window. Distinct attachments act on separate circular words, so their relative execution order is immaterial.

**Last join — sound.** There is now one word per slow state. At the surviving windows each actual letter is a fixed group, its slow fibre label, and fast label zero, also at infinity. Each crossing comparison therefore runs over all $`D^2`$ fibre-label pairs once both before and after the slow permutation. This is the precise hypothesis of the parent's final routing argument, including any extra segments. One cut per word and one cycle of states give a single circle. Coverage follows from the aggregate pair counts, since the blocks partition the cross pairs and the corrected collections supply precisely the internal pairs.

### Section 4 — sound

**Collection table.** [ranges.cpp](../checks/referee/ranges.cpp) enumerates nondecreasing factor lists including repetitions through 4,000,000. There are 52,171 distinct products, 201 with multiple factorizations. I maximized the smallest factor plus one for each product. I seeded the table at 0, 1, 17 through 33, and all $`v\equiv243\pmod{486}`$. For $`t\le1500`$ I used an integer knapsack indexed by exact number of nonempty extra groups and their total size, introducing sizes in increasing order with repetition. Empty extras can be dropped and further full groups count as extras of size $`t`$. For larger $`t`$ I used quotient and remainder, checking the slot limit including zero remainder. This reproduces the manuscript's family of bounds. Processing in increasing $`t`$ is valid since each new output is at least $`17t`$ and all inputs are at most $`t`$.

I retained and replayed a decomposition for every finite nonseed entry in increasing output order. Each replay checks group count, capacity, sizes, cost and slack. There were 8,249 seeds, 27,180 entries from small $`t`$, 3,928,187 from large $`t`$ and 36,385 missing entries. The last missing entry and last failure of $`100(\bar C(v)+1)\le v`$ are both 73,405. At 73,406 the bound is 410. The smallest margin $`v-100(\bar C(v)+1)`$ from there through 4,000,000 is 29,944 at 74,644. Missing entries mean only that this procedure found no certificate.

**Coverage.** For each $`n`$ I considered eligible $`D`$ in $`[\lceil n/650\rceil,\lfloor n/600\rfloor]`$. Throughout this search $`25D\le333325`$. I tested the unique one-cut remainder where possible. For two cuts I intersected the sorted eligible sizes with their reflection about half the required sum using two pointers. A sum too small eliminates the smaller endpoint and a sum too large eliminates the larger one. At equality I allowed both orders. A separate check substituted each returned witness into the size identities, group constraints and both applicable counting tests.

| Inclusive range | Orders checked | Case (a) witnesses | Case (b) witnesses | Misses |
|---|---:|---:|---:|---:|
| 1,700,000–8,000,000 | 6,300,001 | 6,019,643 | 280,358 | 0 |
| 1,697,376–1,699,999 | 2,624 | 0 | 2,624 | 0 |
| 1,200,000–1,549,999 | 350,000 | 170,444 | 179,556 | 0 |

At 1,700,000 take $`D=2825`$, $`(r_1,r_2)=(243,4757)`$ with $`(c,c_1,c_2)=(36,1,24)`$. Then $`k_1k_2=9\cdot190=1710`$, while the two required bounds are $`889+315`$ and $`889+207`$. At 8,000,000 take $`D=12317`$, $`r=301875`$ with costs 41 and 46. Full results are summarized in `ranges.log`.

**Intervals.** The condition $`N(t)\ge26`$ is exactly existence of a factorization with all factors at least 25. The 4,522 grid members from 12,013 through 300,121 cover the required period. The first is at most 12,360 and the maximum ratio satisfies $`10065\cdot12947-10000\cdot13031=1555>0`$. Divide real $`Y\ge12000`$ by $`25^j`$ into $`[12000,300000)`$ and take the first grid member at least the scaled value, allowing the last member above 300,000. The initial comparison or the preceding gap gives the upper bound. Multiplying back preserves membership. This also covers exact grid points and powers at the period boundary.

**Induction.** The first ratio inequality, cleared of denominators, has slack
```math
1800(v-73406)-1751v=49v-132130800.
```
It is 63,869,200 at 4,000,000 and 63,869,249 at 4,000,001, increasing thereafter. The lower endpoint $`v/18`$ exceeds 222,222. The chosen integer $`t`$ gives $`73406\le r=v-17t\le t<v`$, so both inputs are in the induction range even at equality. Eighteen groups fit. Substitution gives $`v/100-17`$, stronger than required.

**Infinite tail.** The second slack is
```math
65000(n-73406)-64375n=625n-4771390000.
```
It is 228,610,000 at 8,000,000 and 228,610,625 at 8,000,001, again increasing. Here $`n/650>12000`$, $`25D\ge25n/650>73406`$ and $`73406\le r=n-625D\le25D`$. Write $`r=25k+s`$ with $`0\le s\le24`$. Then $`k\ge2936`$ and $`r/100-1=k/4+s/100-1\le k`$. Also $`c\le D/4-1`$ and $`C(r)\le D/4-1`$. Thus $`D-c+1\ge3D/4+2`$ and $`2936\cdot3>26`$ gives the strict comparison against $`26D/4`$. This proves the last application of Lemma 3(a).

## Complete constructions

[circle.cpp](../checks/referee/circle.cpp) built two full words in memory, concatenating rotations for single-cut joins and explicitly following segments at each attachment. These examples use explicit assignments of good blocks. For the input collections used here, neither example passes the sufficient greedy inequalities in Lemma 3. In the first, the full-group test would require $`600\ge595+22\cdot24`$. In the second, case (a) would require $`26(27-26+1)\ge676`$. The explicit assignments below establish feasibility directly.

| Order | Cut sizes | Attachments | Cuts | Length | Cyclic pair checks |
|---:|---|---:|---:|---:|---:|
| 17,443 | 606 and 637 | 595 | 496,215 | 304,240,806 | 912,722,418 |
| 17,540 | 665 | 676 | 492,208 | 307,634,060 | 922,902,180 |

For 17,443 I used $`D=27`$, $`m=675`$. The internal decompositions are $`21\cdot31+24`$, $`19\cdot31+17`$ and $`20\cdot31+17`$, giving 23, 21 and 22 circles respectively. The cut groups have partial fibres of 6 and 12 points. Index good blocks by their two complete-fibre indices $`0\le i<24`$, $`0\le j<25`$. In row $`i`$, give the 23 columns other than $`i,i+1`$ to full group $`i`$. These have distinct [receiving] fibres by transversality. Give column $`i+1`$ in rows 0 through 20 to the first cut group and column $`i`$ in rows 0 through 21 to the second. This uses 595 of 600 good blocks. The numbers of slow blocks with 24, 25 and 26 nonempty fibres were respectively 2, 77 and 650. The numbers of fast blocks of those sizes were 2,622, 66,981 and 386,022.

For 17,540 I used 26 circles per group from $`25\cdot27`$ or $`24\cdot27+17`$. Index the 26 good rows by the complete fibres of the cut group and the 27 columns by the fibres of another group. Column zero serves the cut group in each row. In the first 25 rows the remaining 26 columns serve one distinct full group per row. This independently reproduces the counts of §5.

For each single concatenated word I checked its length, read every cyclic position at each lag including wraparound, rejected self-pairs and duplicate bits, then checked every cell of an $`n`$ by $`n`$ byte array. Every off-diagonal mask was 7 and every diagonal mask was 0. See `circle.log`.

## Reproduction and scope

Run `bash replay.sh` here with GNU C++17. The script builds and runs the three programs serially with assertions enabled, local compiler scratch space and a 4,800,000 KiB virtual-memory cap. The complete-circle run used about 959,000 KiB peak resident memory. All mathematical checks use integer arithmetic. After building, `./ranges --save` additionally writes the full decomposition table to `bounds.tsv` and the 6,300,001 witnesses to `witnesses.tsv`. The latter columns are $`n,D,r_1,r_2`$ with $`-1`$ in the last column for case (a). The default run checks these data in memory. The large words are regenerated on each run.

**What I did not check**

- I accepted the parent's infinite seed construction and the already refereed general cutting and transversal arguments. I checked their hypotheses here and independently checked the finite data used in my constructions. I did not re-referee the parent theorem, `general-k.md`, or the Lean files.
- I did not run the [authors'] verification or search programs, certify their runtimes, or check their implementation line by line. I examined their data conventions and the relevant table and search restrictions. My computations used the [given] mathematical data and independent code.
- I did not verify the separate trial with up to five cut-down groups, determine exact minima $`C(v)`$, or establish any nonexistence result for smaller orders.
- I checked witnesses throughout the main finite interval and built the two complete words above. I did not materialize words at the million-letter orders or formally mechanize the paper proof.
