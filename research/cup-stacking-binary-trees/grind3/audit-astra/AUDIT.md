# Referee report on cup stacking in complete binary trees

**Verdict — SOUND** for the specified game, every height $h\ge4$, every target, and the supplied files. I found no fatal error, missing base case or unresolved mathematical gap. I did get two checkers to accept impossible instructions on synthetic input. Neither occurs in the proof data. Both are reproducible below.

I audited [RESULT.md](../RESULT.md) and [proof.md](../proof.md) in `research/cup-stacking-binary-trees/grind3/`. Line references below use that directory as the base. The inherited sources are `research/cup-stacking-binary-trees/` and its `allv2/` at commit `4b4bab0f0285435e5f7a6cb89e4187e816a97a47`. The new directory is outside that commit. The SHA-256 of the 591-line proof is `a74f91309b4d7cf9d1c62ef9e5dbd32dea3c31430fb10a5850ec306627ad653d`.

I used the rules and height convention in the question. This is an offline mathematical and computational audit. I did not verify the published conjecture's wording externally. The infinite part rests on the argument below. The computations establish finite premises and test particular instances. There is no new proof-assistant certification.

## Findings

### 1. Fractional mover counts pass the inherited band checker — fixable

**Location** — `../allv2/check.py` lines 79–123 and 224–230, used at `arithmetic.py` lines 15–19 and 91–95. Relevant to `proof.md` lines 285–288 and 349–364.

The inherited JSON loader accepts floats. In particular the bounds on $k,u$ at line 94 fail to establish integrality. I supplied $K=3,L_0=L_1=7,L_{max}=8,w=41$. Within each child use the verified single-stack plays in `blocks.json` on ten blocks ending at leaves and six ending at height one. The only step is

```json
[8, [15, 1], 0, 1.6666666666666667, 6]
```

The checker accepts and reports twelve stacks of size 40 at height one. The cross distance is 15. Floating multiplication gives ten movers and a gain of 25 per receiver. After the block plays every stack is a multiple of 15, an invariant under whole-stack moves. Size 40 is impossible from this position. This refutes the validity of that instruction sequence. A different, genuine file for the same band gives four stacks at height three and eight at height zero.

**Impact and remedy** — I rejected noninteger number tokens when independently reading all 310 ordinary band files, required integer step fields, replayed the blocks and deducted both child inventories. All passed. Make the inherited reader reject noninteger tokens and check integer types for the level, scale and step fields before use. Keep the counterexample as a negative test.

### 2. The standalone packing verifier can accept fractional packets — fixable

**Location** — `packing.py` lines 49–62, `arithmetic.py` lines 98–134, `proof.md` lines 465–474.

For $p=42$, supply `[1,0,1,0]` and demands `{41: 2}`, the witness `[(41,2,(0.5,0,0.5,0))]` passes. The true packets have sizes 42 and 40. Their subset masses are 0, 40, 42 and 82. No first bin can receive 41.

**Impact and remedy** — The production verifier consumes rows from `allocate`, which uses integer operations on the validated inputs. The separate capacity proof also applies. My independent reconstruction fills every bin with whole packets. Checking the integer types of counts, demands and multiplicities in `verify` would make the stated independence robust to this class of allocator errors.

[probes.py](probes.py) reproduces both findings in memory, including control cases. [The log](probes.log) gives the accepted outputs. I found no issue requiring a change to the mathematical construction or the supplied certificates.

## Proof audit

### Lines 1–92 — definitions, transport, paths and splitting

The heap labels with leading 1 encode root paths. Swapping children along a path sends any vertex of a fixed depth to any other. In the export host the sink lies beyond the root, so a tree vertex of height $j$ has distance $c+m-j$. The tail occupies precisely the first $l$ ancestors of the root. Extra path vertices in an embedding can be ignored if they are never endpoints.

A move empties its source permanently. Hence a final occupied target never moves. Equality of source sizes, positivity at destinations and preservation of the distances used imply transport by induction on the moves. Extra cups on a receive-only vertex are harmless. For a path with one vertex there are no moves. For a longer path the far endpoint of the other $n-1$ vertices is exactly $n-1$ away. The two subpaths to an interior target share only that target. Collecting an interval of length $k$ at ancestor index $k$ therefore works whenever the index lies in the interval.

Splitting gives children of height $m-1$ at distance $c+1$, with tails $l+1<c+1$ and zero. Their occupied sets partition the original cups apart from the sink. The old root belongs only to the first tail. Every final source in either child tree lies in the parent tree. Both weight and the plus condition are preserved. This justifies iteration even for $c=1,l=0$ and for maximal tails.

These checks recover the needed parts of `../proof.md` lines 72–161 and `../allv2/proof.md` lines 50–102 and 114–166. The proof has no dependency on the earlier asymptotic estimate, Theorem R, or success of the mixing construction.

### Lines 94–110 — the integer packing lemma

A bin reserves mass $P(2u+1)\le P(2P-1)<2P^2$, leaving positive demand. The remaining demand and packet totals still agree. Successive maximal prefix cuts are nondecreasing. Each shortfall is between 0 and $P-1$, including when an exact cut is possible, with zero at both ends. A bin's error is a difference of adjacent shortfalls. Total excess equals total deficit and each magnitude is below $P$. Swapping a reserved larger packet in an excess bin for a smaller packet in a deficit bin corrects one unit at both ends. No bin needs both signs of correction or more than its reserve.

### Lines 112–165 — simultaneous induction and resources

For fixed $w$ the splitting argument is a finite reduction in height to $L$. At $L$ the only recursive weights are $2L,2L-1,2L-4$, or the indicated finite replacements. Each half contains $2^{L-4}$ bottom blocks. My independent lower bounds use $H\ge T$ and the inclusive upper endpoint of each constant-level interval for the decreasing ratios.

| Level | Group mass | Lower bound on $w/P^2$ | Lower bound on $H/w^2$ | Lower bound on $H/(wQ)$ |
|---|---:|---:|---:|---:|
| 45 | 7,680 | 16,384/2,025 | 30 | 4,096 |
| 100 | 30,720 | 16,384/625 | 240 | 549,755,813,888 |

In the final range put $n=\lceil\log_2 w\rceil$. Both $100\cdot32770^2\le2^{46}$ and $1600n^2\le2^{n-1}$ hold, the latter at 46 and then by growth of $2^{n-1}/n^2$. Thus $25P^2\le w$ before selecting donors. The smallest auxiliary weight is $2L-4\ge65536$, exactly the threshold at $L=32770$. The largest is strictly below $w$. Also $4(L-5)\ge2L-4$, and the sink distance $L+1$ admits tails through $L$. Donor levels are at most $L/2$ even after taking the common level.

Now $J\ge w^4$, and $Q=(15/8)2^s\le(15/8)\sqrt J$, so $H/Q\ge\sqrt J/2\ge w^2/2$. This gives both mass bounds with room to spare. All ranges give $L\le w/4$. Repetition at a higher level multiplies each population by the same factor. The consecutive heights need only agree within a donor class.

### Lines 167–228 — redirection, all tail lengths and rounding

The top tree of a half stops at depth $L-4$ below the main root and has $J/16-1$ cups. Its root is $L+1$ from every opposite leaf. For $0\le l<L$, the left auxiliary tail has length $l+1$, including the root. Internal distances are preserved. A move from the auxiliary tail directly to its sink could break redirection, since the path bends in the real embedding. The plus condition excludes exactly this hazard. Only jumps from the upper tree need the new sink distances. Each has length at most $2L-4$. Removing the sink moves leaves their sources intact and distinct, since none can occur later in the original play.

For $L\le l<w-L$ put $N=l+1$, so $L+1\le N\le w-L$. For $N\le3L$, index $N-L$ lies in $[0,N-1]$ and $N\le w/2$. Otherwise $a=\lfloor(N-L)/2\rfloor\ge L$. The first index $a-L$ lies in $[0,a-1]$. The second, $N-a-L$, is either $a$ or $a+1$, at most $N-1$. Their distances are exactly the two interval lengths. The larger is $\lceil(N+L)/2\rceil\le\lceil w/2\rceil$. This includes both parities and the change at $N=3L+1$. Assign these packets to different leaves.

Left receives $J/16-1$, right receives $J/16+l$. These sum with both bottoms to $2J-1+l$. For the band use zero incoming supply. Write $r=H/w$. Nearest rounding gives
$$
|k/r-1|\le 1/(2w-1)+w/(2H)\le 61/(60W).
$$
Either nearest choice suffices. The identity $n_1-k/2=k(w-1/2)-H-\delta$ bounds both deviations from half by $3w/2\le r/20$. In particular $0.44r\le n_j\le0.56r$, even with the largest tail.

### Lines 230–281 — matching total mass and individual loads

One half contains $T/Q=2^{L-1-s}$ whole groups. Since $k\ge0.99\cdot4000Q$, rounding $3k/4$ up to a multiple of $Q/15$ adds less than $0.01k$. Also $15q\le15k<T$. Thus $0.24k\le b\le k/4$, giving $Q\le b\le\min(n_0,n_1)$. The three block counts sum to $k-b=q$. Varying the number $x$ of 6+9 pairs gives
$$
R_1=15(n_1-b)+8b+x,\qquad 0\le x\le b.
$$
Every residue modulo $Q$ occurs. The complementary demand is then divisible as well because $D_0+D_1=T-15q$. Using the same $q$ on both sides is essential here. The assignments in opposite directions use disjoint groups.

Even charging each class for the full upper supply gives
$$
D_j/H\ge0.44(1-1/w)-15.15/w-1/16-1/(30w)>0.37.
$$
The lower bound increases with $w$ and holds at 65,536. Across the root a donor of local height $i$ is exactly $2L-i-j$ from any opposite receiver at height $j$. The number of packets of each selected size is at least $fD_j/P$, sufficient because $0.37\cdot8/4=0.74$ and $0.37\cdot25/10=0.925$ both exceed 0.56. There are more than two leaf receivers. After the optional path deductions every demand is at least $w/2-17>w/4\ge2P^2$. Deducting the special packets from their bins and from the incoming supply preserves the required mass equality. The other upper packets go only to leaves.

All recipients stay occupied until the assignments finish. The band has the two asserted heights, each with fraction at least $0.44/1.01$. The export's final sources are in the tree, their distances to the true sink equal their sizes, and the sink is occupied. This proves both inductive claims for all admissible weights and tails.

### Lines 283–364 — populations, lifting and shaving

* `verify.py` lines 13–31 and 54–59 use the correct bottom ranges. Width seven gives $127\cdot2^{m-6}=254\cdot2^{m-7}$ cups. Signed vertex $x\le0$ is $1-x$ above the root, comparable to every tree vertex and every tail vertex. Positive heap distances in `../allv2/check.py` lines 15–39 are correct because shifting the larger index ascends a deeper vertex or one of two equally deep vertices until the lowest common ancestor. The replay requires both endpoints occupied and moves the entire source. `verify.py` line 22 also rules out self-moves by positive stack size.
* Lines 38–53 and 60–109 of `verify.py` use earlier rows only, equal child heights and matching widths or the correct asymmetric tails. A reused row denotes another disjoint copy. The left child's first tail vertex becomes the parent root. Pops from separate pools occur before any new stack becomes available, including when mover and receiver types coincide. An added tail of length $t$ is collected at distance $t-h+j$ above the root, between 1 and $t$. Its jump length is $t$. The receiver must exist in the prior population. The mass and height checks exclude leftover tail sources. The filename fixes the final height and code, and all surviving types must have the required weight. `arithmetic.py` lines 24–42 enforce admissibility for exports and exact donor packet counts.
* The inherited band rule reserves both roles jointly per child and only then doubles the remaining and new inventories. The scale factor is $2^{\max(0,h-1-L_1)}$. Truncating after the last genuine step preserves types and divides counts by the exact power of two. The extension to $L_0=K$ needs just one base block. The inequality on the usable level is tested when applying the band. See finding 1 for the integer-domain qualification.
* Lifting makes $2^{m-s}$ disjoint copies. A width-$d$ removal requires $m\ge d$, so the upper tree retains its root. Its distance to the sink and its tail are unchanged. Final sources from the removed band and from a shorter plus export all lie in the original tree. The shorter export's packet **sizes** are unchanged even though its local heights differ. This is what the upper supply computation needs.

### Lines 366–474 — the large finite records

For type 0 no upper vertices are used. For type 1 the right top has no tail and sends $2^{L-4}-1$ left, the left top includes the root and parent and sends $2^{L-4}+1$ right. For type 2 the difference between the seven- and four-layer half masses is $7\cdot2^{L-7}$. Lifting a width-three band into the top adds four to each local height, so its packet size $2L-4-i$ is the distance to an opposite leaf. This gives the exact three values of $H$ and the offsets used in `arithmetic.py` lines 68–96 and 136–178. Only type 1 needs two different plans. Reflection gives a disjoint second copy of the other plans.

The restrictions on $q,k,n,x$ enforce all four block counts. The residue rule takes the lower middle feasible value of $x$ when feasible. In `Stock.row` a full round subtracts the same size everywhere. The extras go to distinct bins of highest remaining demand, and merging equal demand classes loses no relevant identity. Every bin is checked positive after all deductions. Division by $Q$ cannot discard a remainder because `match` checks each exact product separately. Both group counts are positive and their sum consumes exactly the unreserved groups. The two donor files in a class, when both used, have the same level and weight and packet counts differing by one.

In `Stock.match` the guessed count is immaterial once $n\ge1$, $0\le pn-d\le3n$ and both global sums are checked. After placing the residue indicator, provisional counts at heights 3 and 0 are respectively $a/3,b/3$. One pair replaces one of each, three ones replace two zeros and one three, and three twos replace one zero and two threes. Hence the conservative capacities suffice. The first inequality permits all triples and the second leaves enough slots for pairs. The remaining totals at 0 and 3 are forced by the two global sums. `packing.py` lines 10–46 interleave these operations only within runs whose triples have already been assigned. Later triples have their own untouched bins. Lines 49–62 check the four totals and the entire demand multiset. See finding 2.

My independent implementation computes the full-round allocations by cumulative ranks and starts with the provisional 0/3 counts. It assigns triples in ascending demand order, then pairs in reverse, and checks the four actual packet counts against every bin and supply. The 190,161 records passed across **623,536 classes**, represented in 7,801,318 runs. This counts the symmetric plans once.

## Finite obligations, lines 476–530

`check.py` lines 59–76 call all six checks. `verify.py` refuses optimized Python. The inherited loader is used, but `Stock.__init__` resets the levels from ordinary bands before any theorem deduction. I rebuilt the tables without loading a single mixed state. The following comparisons use the concrete integer data.

| Premise | Enforcement | Independent result |
|---|---|---|
| F1 | `arithmetic.py` 36–42, 49–55 | In height order 0–3 the vectors for 89, 90, 199, 200 are (8,29,30,21), (7,30,30,20), (4,15,30,29), (18,39,53,45). Both middle entries meet the specified fractions. Doubling the 199 vector preserves them. |
| F2 | `arithmetic.py` 56–66 | All 46 and 101 tails respectively. Bit sets per height, only whole-tree bank seeds and fitting width-four or width-seven bank removals, fixed distance and fixed tail. I also reconstructed packet histograms for all 147, with priority given to width seven. |
| F3 | `check.py` 11–17, 61 | All four exact size and height lists from legal moves on 15 unit stacks. |
| F4 | `arithmetic.py` 189–199 and `../allv2/check.py` 253–320 | All 4,060 required target pairs and all 540 required $G$ pairs. In fact each of those 540 admits length one. |
| F5 | `arithmetic.py` 45–47, 177–187, 200–202, 217 | All 65,436 weights from 100 through 65,535. The largest minimum level is 34. |
| F6 | `arithmetic.py` 33–35, 177, 203–217 | All 32,713 columns, 133,553 distinct required pairs after overlaps. I propagated bits indexed by distance, using the actual fitting weights for each height. |

For F4 the inherited export table processes increasing $m$, with $c\le68,m\le128,l\le6$ and $l<c$. Splits use two previously proved child exports, and shaving requires both a fitting band and an existing smaller entry. The inherited weight cap 2020 never binds. The root table starts at zero and checks the smaller root before extending. Height two never entered my root table. The target table requires the shorter target and every side export in the **same** run. The two assertions in `closure` check the full rectangle clipped by $t\le h$ and the separate export range. Direct bank entries inserted here only need existence. The optional move generator uses concrete lists separately.

F6 uses $M=260$ precisely for $267\le c\le2999$ and 130 elsewhere. The last four heights are required even when $c-2>M$. Since $M+c<W$, they are legitimate seeds. For each $m>M$ with $m+c<W$, the F5 band fits and the predecessor is at least $M-3$. Induction by steps of four fills all residue classes. This works without requiring $m-4\ge c-2$ on the first reductions.

## Section 6, lines 532–568 — no height or depth gap

The vertices split into the subtree at $p_l$, the $l$ path vertices before it, and the $l$ off-path subtrees rooted at $g_0,\ldots,g_{l-1}$. The first subtree contains the target, including when $l=t$. The off-path root at index $d$ has height $m-d$ and distance $c-d$. The zero-tail exports touch none of the path cups before the final export, which uses them in order from $p_0$ through $p_{l-1}$. All distances to the real sink, including from the tail, are now preserved. Only that sink is shared by the plays.

For $2\le c\le55,m\ge100$, if $m+c\ge W$, then $3m\ge c$ gives the length-one witness directly. Below that threshold, F4 includes 100 through 104. The step starts at 105, so $m-4\ge101$. Keep the same $l$ throughout that step. Each required export has $d\le5$, $c-d\ge2$, $m-d\ge100$ and weight $m+c-2d\in[100,W)$. Each band fits. The smaller exports are precisely those of the witness at $m-4$. There is no need to change witnesses midway or cross the large-weight boundary with a subsidiary export.

| Target case | Source of the move sequence | Smaller target height |
|---|---|---|
| $4\le h\le100,\ t\le\min(h,54)$ | F4 | Already checked |
| $h>100,\ t=0$ | Width-four band of weight $h$, F5 below $W$, Section 3 from $W$ on. The root stays occupied. | $h-4\ge97$ |
| $h>100,\ 1\le t\le54$ | The preceding $G$ assertion at $m=h-1, c=t+1$ | $h-l\ge95$ |
| $55\le t\le h$, including $h\le100$ | Length one. Here $m\ge c-2$ and $c\ge56$, so $3m\ge c$. Use Section 3 when $h+t\ge W$. Otherwise $2c-2<W$, hence $c\le32768$, exactly in the finite export range. | $h-1\ge54$ |

In each descent $0\le t-l\le h-l$. At $c=32768$ the last finite column needs the two heights 32766 and 32767 in the deep range. At $c=32769$ even the first deep height has weight at least $W$. Equality at $h+t=W$ goes to Section 3. These cases exhaust the induction domain.

I cross-checked the induction with a second computation in `finite.py` (`sweep`). It carries distance bits through the actual band levels without the cutoff $M$, and target depth bits through the previous height, using the verified length-one witnesses for the shallow extension. For the large-weight region it tests the criterion for Section 3. This is a check on coverage, with the large-weight theorem as a premise. The [sweep](finite.log) passed all 2,147,581,943 height and depth pairs from height 4 through 65,536. It also checked all 1,070,173,082 deep finite export pairs, independently of the last-four shortcut.

## Section 7, lines 570–591, and independent experiments

* [local.py](local.py) aligns depths and computes the remaining distance from the bit length of the XOR. Live stacks are removed from a map when used. It replays the 6 inherited direct root files, 24 target files, 331 exports, five extra short exports, two stored leaves, the block plays and all inherited band bases. It expands the recursive instructions to actual move lists and replays the final host from scratch, including every export to its sink. [Results](local.log) give 25,183,288 moves in 1,676 bank files and 3,716,121 in 701 wide files.
* [short.py](short.py) forces the named width-four chains at weights (30,26), (31,27), (32,28) and uses the specific short exports. The [three complete plays](short.log) end correctly at $(15,15),(16,15),(16,16)$. The first uses the 128-move $X(6,16)$.
* [targets.py](targets.py) chooses the longest feasible descent in the small table and plays on an array of actual vertices. It checks each whole-stack transfer, final mass and move count. [All 221 pairs through height 20](small.log) passed in 83,885,542 moves. [Ten further plays](targets.log) at heights 21–23 used 92,274,668 moves, including root 1 at height 21 and randomly selected leaves 4,156,831, 4,563,273 and 12,394,479 respectively. Six further random internal targets included depth 19 of height 21. The seed was 386962.
* [examples.py](examples.py) turns six random arithmetic records into [32,662,558 actual moves](examples.log), with seed 149715. It reserves the last groups for receivers, reconstructs the upper stacks, and uses the independent allocations. The records include $X(21,465)$, $X(22,1034)$, two width-four and two width-seven bands. It checks the final export mass or all surviving band weights.
* [large.py](large.py) uses exact fractions and integers. For large trees it works with multiplicities. It executes the prefix correction by batching identical consecutive cuts, then checking the integer contents of each distinct bin and all packet totals. For an upper export split into $B$ subtrees of level $s$, the tail lengths sum to $t+B-1$, since every split adds one. The prescribed output counts are affine in the tail, which allows aggregation. This test relies on the lower-level export theorem for those supplies. It does not replay exponentially large trees vertex by vertex.
* The [large-weight tests](large.log) include every $l=0,\ldots,65490$ at $w=65536,L=45$, 17 tails per additional weight across the three ranges, and maximal tail at $2^{131072}$. There the recipe uses donor levels 100 and 45 for $P=2^{20}$ and $P-1$. Other tests straddle $2^{20}$, $2^{46}$, and the first increase of the logarithmic level at $2^{8192}+1$. The seed was 5477. Path targets were played explicitly for every position on paths of lengths 1–100.

## Reproduction

I used Python 3.12.3 with assertions enabled. Run the following from `grind3/audit-astra/` in sequence. Only `probes.py` imports upstream checker code. The other scripts use the certificate data directly. `finite.py` includes the local checks and then verifies all records, all six premises and the coverage sweep.

```sh
python3 -B local.py
python3 -B finite.py
python3 -B large.py
python3 -B short.py
python3 -B targets.py --small
python3 -B targets.py
python3 -B examples.py
python3 -B probes.py
```

Separately I ran the upstream `python3 -B check.py --expand`, `python3 -B mutate.py` and `python3 -B moves.py` from `grind3/`. Their outputs [expand.log](expand.log), [mutate.log](mutate.log) and [moves.log](moves.log) matched the supplied logs byte for byte. The 11,991 rejected mutations in that suite do not test the two fractional examples above. The upstream checks supplement the independent verification.
