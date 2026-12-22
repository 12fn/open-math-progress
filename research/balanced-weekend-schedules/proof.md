# Rematch spacing in balanced weekend tournaments

Let $`n=2q\ge8`$, $`m=n-1`$, and let $`D`$ be Hoshino's 1-norm, the total deviation defined in the [README](README.md#exact-statements). Write $`M(n)`$ for its minimum over valid schedules. We prove

```math
 q^2-1\ \le\ M(2q)\ <\ 7q^2,\qquad M(2q)=q^2+O(q).
```

Section 1 alone answers [Hoshino, AAAI 2018, Problem 3](https://cdn.aaai.org/ojs/12076/12076-13-15604-1-2-20201228.pdf#page=7) in the negative. Section 2 improves its lower bound. Section 3 verifies the published existence and upper bound for the full range. Section 4 is an independent construction for the leading coefficient. It works only for very large $`n`$, about $`8.6\cdot10^9`$ and more as written.

Section 1 is also checked in Lean ([scope](lean/faithfulness.md)). Sections 2 to 4 are paper proofs, apart from two numerical inequalities.

## 1. A signed sum over the two games

We use slots $`1,\ldots,2m`$. Each team plays once per slot. Each unordered pair plays once in each half, at opposite venues, with at least one intervening slot. Each team has exactly one home and one away game on each weekend $`(2w-1,2w)`$. Indeed, at most one away game per team and $`n`$ away appearances per weekend force equality.

For a pair $`i,j`$ write $`a=a_{ij}`$ for the first slot and $`z=z_{ij}=m+b_{ij}`$ for the second. Then
```math
 D=\sum_{i<j} |(z-a)-m|=\sum_{i<j}|a-b|.
```
Write $`s_{ij}=1`$ for $`i`$ at home in the first game and $`-1`$ otherwise. Its second sign is $`-s_{ij}`$, and $`s_{ji}=-s_{ij}`$. Let $`B_i`$ be the sign at slot $`m`$. The first $`m-1`$ slots cancel in weekends, so $`\sum_{j\ne i}s_{ij}=B_i`$. At slot $`m`$ there are $`q`$ teams of each sign.

Let $`P(t)`$ be one on odd slots and zero on even slots. The weight $`W(t)=t+P(t)`$ has the same value on the two slots of each weekend. For each team its weighted home sum minus weighted away sum is zero, giving
```math
 \sum_{j\ne i}s_{ij}(W(a)-W(z))=0.
```
Adding $`m`$ times the first-half sign sum and multiplying by $`B_i`$ gives
```math
 m=\sum_{j\ne i} B_i s_{ij}\big(a-b+P(a)-P(z)\big).
```
Sum over teams. A pair on the same side of the partition by $`B`$ cancels. For a cross pair name the positive team $`i`$, so the two endpoints together give **twice** the same term. Consequently
```math
 \frac{nm}{2}=\sum_{\mathrm{cross}} s_{ij}\big(a-b+P(a)-P(z)\big)
 \le\sum_{\mathrm{cross}}|a-b|+q^2\le D+q^2 .
\qquad\text{(1)}
```
Thus $`D\ge q(q-1)=n(n-2)/4`$. No step requires No-Repeat. Since $`D\ge n^2/8`$ for $`n\ge 8`$, for any real $`c`$ and $`r<2`$ the strict inequality $`D<c n^r`$ fails for every sufficiently large even $`n`$ (take $`n^{2-r}\ge 8c`$).

**Relation to a cut count.** In the two local words, use the first signs and the negated second signs. An odd prefix ends with an unpaired first sign in the first word and leaves only $`B_i`$ in the second. A difference of magnitude two requires at least two incident pairs crossing the prefix boundary, since an edge present on just one side of the comparison contributes at most one. A pair crosses $`|a-b|`$ boundaries at each endpoint. Each first-half same-side game has one endpoint disagreeing with the alternating pattern starting at $`B_i`$, and slot $`m`$ has none. There are $`q(q-1)`$ such games and at most two per disagreeing team-weekend. The odd cuts alone therefore give $`2D\ge q(q-1)`$. On even prefixes the first sum is zero and the second is $`B_i`$ plus the last negated second sign. This gives the same charge from the full weekends of the second half, disjoint from the odd cuts. Equation (1) keeps track of the same two parities by one weight.

## 2. The cost of changing the pattern

Write $`H_i(t)`$ for the first sign at local slot $`t`$ and $`J_i(t)`$ for the negated second sign there. Normalize by the alternating pattern,
```math
 x_t=B_i(-1)^{t-1}H_i(t),\qquad y_t=B_i(-1)^{t-1}J_i(t).
```
For a fixed team, $`y_1=x_m=1`$, $`x_1=x_2,x_3=x_4,\ldots`$, and $`y_2=y_3,y_4=y_5,\ldots`$. Read the signs along the chain
```math
 y_1,\ x_1=x_2,\ y_2=y_3,\ x_3=x_4,\ \ldots,\ y_{m-1}=y_m,\ x_m .
```
The number of changes equals $`\#\{t:x_t\ne y_t\}`$. It is at least two unless both words are identically $`+1`$ after normalization. At most one team in each side can have that property, since two such teams on the same side could never meet. The total number $`T`$ of disagreements is therefore at least $`2(n-2)`$.

Subtract (1)'s identity from $`D+q^2`$. The excess $`E=D-q(q-1)`$ is exactly
```math
 \sum_{\mathrm{same}} |a-b|+
 \sum_{\mathrm{cross}}\big(|a-b|-s_{ij}(a-b)+1-s_{ij}(P(a)-P(z))\big).
```
All contributions are nonnegative. In a cross pair, both endpoints have the same normalized sign in each leg. The final $`1-s_{ij}(P(a)-P(z))`$ counts its legs with normalized sign $`-1`$, because $`m`$ is odd and
$`P(a)-P(z)=\big((-1)^{a-1}+(-1)^{b-1}\big)/2`$.

A mirrored same-side pair produces no disagreement at either endpoint in its slot. All nonmirrored same-side pairs together touch at most $`4\sum_{\mathrm{same}}|a-b|`$ team-slot positions (two endpoints and two local slots per moved pair). At any remaining disagreement both games must be cross games and one normalized sign must be negative. Each negative cross leg can cover at most two such positions. Hence $`T\le4E`$ and
```math
 D\ge q(q-1)+(n-2)/2=q^2-1.
```
Also $`D`$ is even since $`\sum_{i<j}(a-b)=0`$ by equal slot loads. For even $`q`$ this gives $`D\ge q^2`$.

## 3. All sizes by Hoshino's recursion

This section credits [Hoshino, pp. 6196–6199 and 6201](https://cdn.aaai.org/ojs/12076/12076-13-15604-1-2-20201228.pdf) for both recursions, the seeds and the bound. We give the details for $`p=1`$ with a direct triangle inequality.

The signed matrices in [`checks/certificates/`](checks/certificates/) are the schedules of Tables 4, 10 and 11. Positive entries mean home. For $`n=8,10,12`$ the norms are respectively $`32,164,248`$, each strictly below $`7n^2/4`$. The checker [`checks/check.py`](checks/check.py) verifies all constraints and these sums directly by reading the two venue slots for each pair.

For $`n\ge14`$ take $`k=q`$ if $`q`$ is even and $`k=q+1`$ otherwise. This is a smaller even size at least 8. Put $`u=n-k`$, either $`k`$ or $`k-2`$. Use two groups of $`q`$ teams indexed modulo $`q`$. The four consecutive blocks have lengths
```math
 u,\quad k,\quad u,\quad k-2 .
```
The first is a cross round robin by cyclic shifts of the second group against the first. Use all $`q`$ shifts if $`q=k`$ and all nonzero shifts otherwise. Alternate which group is home, and repeat in block three with venues reversed.

In blocks two and four play two copies of the $`k`$-team solution split after slot $`k`$. For $`q=k-1`$, invert all venues in the second copy and delete the extra team in each copy. In each slot their former opponents have the same index and opposite venues, so play those two against each other keeping those venues. This replaces exactly the missing zero-shift pairs, each inheriting the dates and venue reversal of one old pair.

Every block has even length, so weekends remain balanced. Each half has one meeting per pair since the half boundary occurs after $`k-1`$ of the imported slots. The inserted cross games have spacing $`n`$, and imported spacings either stay unchanged or increase by $`u`$. This preserves No-Repeat. Compactness and venue reversal follow slot by slot.

The $`qu`$ new pairs cost one each. The target spacing grows by $`u`$. Among imported pairs only those whose return is in imported slot $`k`$ miss the increase, at most $`q`$ pairs in that slot. Their extra cost is at most $`u`$ each, and the imported pairs use at most two copies of each original pair. Thus
```math
 D_n\le 2D_k+nu < \tfrac72 k^2+nu \le \tfrac74 n^2.
```
The last difference (right minus left) is $`3k^2/2`$ for $`n=2k`$ and $`3k^2/2-8k+3`$ for $`n=2k-2`$, both positive for $`k\ge8`$. This completes the induction and already gives $`\Theta(n^2)`$ with Section 1.

## 4. A construction with $`D\le q^2+O(q)`$

Here $`q`$ can be any sufficiently large integer. The constants below favor simplicity over a practical starting size. With $`K=512`$ the condition $`R>2d_K+3`$ in Section 4.2 reads $`R\ge537395205`$, so the text needs $`n=2q`$ of about $`8.6\cdot10^9`$ or more. We give the full construction since a power-of-two subsequence would not suffice for the asymptotic assertion.

### 4.1 Scheduling a change of signs

Use two copies of $`q`$ labels, called the positive and negative sides. Each team has its side sign $`B=\pm1`$. All slots in this section are local to a half. Plan the two halves together, recording in the second half the **negation** of the actual venue sign. The default sign in both records is $`B(-1)^{t-1}`$ at slot $`t`$.

Each label has an on/off state shared by its two copies. Start and finish off. At odd slots only, some sets of labels switch. Use the state **after** that slot's switch for the first record and **before** for the second. An on state multiplies the default sign by $`-1`$. Thus the first record cancels on $`(1,2),(3,4),\ldots`$ and the second on $`(2,3),(4,5),\ldots`$. The first record ends and the second starts with $`B`$, as required at the middle weekend.

Except at switches, mirror every meeting. A game on one side requires opposite states and a cross game requires equal states. These rules make the signs opposite at the two endpoints and give reversed actual venues in the return game.

For a set of labels switched on at odd slot $`l`$ and off at odd slot $`r`$, use two fresh cross perfect matchings between its two copies, one at each slot. Interchange those matchings in the second record. This works because the parities agree and the after-state at either end equals the before-state at the other. A label in multiple intervals uses this prescription separately on each. Only these swaps contribute to $`D`$. An interval on $`s`$ labels costs $`2s(r-l)`$, so
```math
 D=2\sum_{t=1}^m \#\{\text{labels on just after the switch opportunity at }t\}.
\qquad\text{(2)}
```

We build the first half, always reserving fresh cross edges. Exchanging the indicated matchings then defines the second. We use the following elementary matching facts. In a bipartite graph with equal parts of size $`N`$, minimum degree at least $`N/2`$ gives a perfect matching. A nonempty set of at most $`N/2`$ left vertices has at least $`N/2`$ neighbors, and a larger set meets the neighborhood of every right vertex. Also a positive regular bipartite graph with equal parts has a perfect matching by counting edges from any subset to its neighbors. In both cases the neighborhood inequalities suffice by Hall's theorem. To see this directly, start at an unmatched left vertex of a maximum matching and follow unmatched edges right and matched edges left. Reaching an unmatched right vertex would permit augmentation. Otherwise every neighbor of the reached left set is matched back into that set, missing at least the starting vertex, a contradiction. Repeated removal decomposes a regular graph into perfect matchings.

### 4.2 Cyclic rounds

Let $`R`$ be the least odd integer with $`8R\ge q`$, and $`h=(R-1)/2`$. Partition the labels into groups indexed modulo $`R`$, each of size eight except for $`8R-q\le15`$ groups of size seven. Take $`K=512`$. Choose $`K`$ fixed positive offsets less than $`h`$ with distinct nonzero ordered differences modulo $`R`$. For example take
```math
 d_j=2K^2 j+j^2,\quad 1\le j\le K,\qquad F=\{d_1,\ldots,d_K\}.
```
For $`R>2d_K+3`$ there is no wrap ambiguity between differences. The difference determines the index difference by rounding after division by $`2K^2`$, then the index sum by division by the nonzero index difference and subtraction of $`2K^2`$.

Use two opening slots, then $`R`$ rounds of eight slots each, then two closing slots. In round $`t=0,\ldots,R-1`$ the on groups are
```math
 t+1,\ldots,t+h\pmod R.
```
Turn on the initial set at the first opening slot. At the first slot of round $`t\ge1`$ turn off $`t`$ and turn on $`t+h`$. Turn off all remaining on groups at the first closing slot. These are all odd slots. Each group has at most two changes during the rounds, as it leaves at most once and enters at most once.

Use cross games within corresponding groups at all four opening and closing slots and for each changing group at its change during the rounds. A group needs at most six such matchings. Distinct cyclic shifts suffice since its size is at least seven. Use the swaps of Section 4.1 at changes. Mirror all other cross games of the opening slots, rounds and closing slots.

In each round $`t`$ pair group $`t+d`$ with group $`t-d`$ for $`1\le d\le h`$ **except** $`d=h`$ and $`d\in F`$. These are on versus off. The changing groups are excluded. On each side play all games of each paired complete bipartite graph in the eight slots, using the same label matchings on both sides. Pad the groups to eight with temporary dummy vertices, use the eight cyclic shifts, and drop dummy games.
Thus in a slot each group of size seven leaves at most one real label idle in its partner, and over the round each real label misses at most one game against that group. Every distinct pair of groups has a unique candidate round, since their sum determines twice the round index modulo odd $`R`$. In particular no within-side pair has been repeated.

### 4.3 Filling all remaining places in these rounds

In round $`t`$ reserve the groups $`t+F`$ in the on state and $`t-F`$ in the off state. Here on/off concerns labels, independent of the positive and negative copies. All reserve labels are free in all eight slots. In each slot the other still-free labels are called exceptional. These comprise available members of the three omitted groups $`t,t+h,t-h`$ and holes from padding. Their number in either state is at most $`3\cdot8+15=39`$. Each individual label is exceptional at most 39 times in total, since it is in one of the three omitted positions in at most three rounds and meets each small group at most once. A label belongs to a reserve group in exactly $`2K`$ rounds, once for each signed offset.

The following details ensure that filling byes never reuses a pair. Within a fixed slot and state we have the same free labels in both copies. We match positive to negative. Process the following two stages in order.

1. **Exceptional games throughout the rounds.** Pair every exceptional vertex in either copy with a reserve vertex of the other copy in the same state. In each slot and state, for each direction separately, choose partners from distinct reserve groups. (This rule is not used later and could be dropped.) Also limit each individual reserve vertex to one such duty **per round**. To see feasibility, work through the slots chronologically. For a given state and direction, in the whole current round at most $`8\cdot39=312`$ reserve vertices have already been selected for this duty. In the current slot at most $`39\cdot8=312`$ vertices are in groups already selected. The exceptional vertex has used at most $`6+39+2K`$ previous cross opponents including the opening, closing and change reservations and all its own possible reserve duties. The sum of these exclusions is less than $`7K=3584`$. Hence a fresh choice always exists. The two directions use disjoint vertices in that slot. Equal numbers were removed from the two reserve copies in each state.

2. **Games between remaining reserves.** Process each slot and state in turn. Each copy has at least $`7K-39=3545`$ available reserve vertices. Forbid all previously used edges, games between corresponding groups, and games in which either vertex would face a group it has already faced in this stage in this round. We check the minimum degree.

   Fix a vertex. Stage 1 and advance reservations forbid at most $`6+39+2K`$ neighbors. In the current round its own previous group choices rule out at most $`7\cdot8`$ vertices. Conversely, at most $`8\cdot7`$ opposite vertices have already met members of its group this round, since that group has at most eight members in its copy. Its own corresponding group costs at most eight further exclusions.

   For games from this stage in other rounds, fix any *different* current opposite reserve group. Two distinct groups can occur together as reserves of the same state in at most two rounds in all. Indeed their ordered difference fixes the two offsets uniquely for $`+F`$ and uniquely for $`-F`$, and each choice fixes the round. Thus there is at most one other such round, and the vertex faced at most one member of that group in it by the within-round rule. This excludes at most $`K`$ more neighbors. Current-round repeated edges were already excluded by the group rule.

   The total excluded on either side is at most
   ```math
   6+39+2K+56+56+8+K=1701.
   ```
   This is less than half the available part size. The matching fact of Section 4.1 now completes the slot and maintains the group rule, proving the induction.

### 4.4 Finishing the schedule

The remaining within-side graph is the same on the two copies. Its maximum degree is at most $`\Delta=7+8(2K+2)`$, coming from the label's own group and the two signed offsets for each of the $`K+1`$ omitted distances. Greedily color its edges with $`2\Delta`$ colors, since at most $`2(\Delta-1)`$ colors can be forbidden by already colored adjacent edges. Split each color into matchings of size at most $`\lfloor q/4\rfloor`$. There are at most $`C=6\Delta`$ resulting nonempty matchings for $`q\ge8`$, since a matching of size at most $`\lfloor q/2\rfloor`$ needs at most three pieces.

For each such matching use a four-slot block starting odd. Choose a set $`A`$ of $`\lfloor q/2\rfloor`$ labels containing exactly one endpoint of each edge, filling with unmatched labels. Switch $`A`$ on at the first slot and off at the third. In both slots use cross perfect matchings on $`A`$ and separately on its complement (swap only on $`A`$). In slot two play the given matching on both copies and fill unmatched places by cross matchings within each state. Slot four is an unrestricted mirrored cross matching with all labels off.

Every required cross matching here has equal part sizes at least $`\lfloor q/2\rfloor-\lfloor q/4\rfloor`$. The previous cross degree per vertex is bounded independently of $`q`$ by $`6+39+16K+4C`$, since each label has at most eight slots in each of $`2K`$ reserve rounds. For sufficiently large $`q`$ the part size exceeds twice this bound. Section 4.1 therefore guarantees every matching.

At most $`8R+4+4C\le q+19+4C`$ local slots have been used. For sufficiently large $`q`$ this is strictly less than $`m=2q-1`$. Each vertex has played all $`q-1`$ opponents on its own side and one game per slot. Thus the unused cross graph is regular of degree exactly the number of remaining slots. Decompose it into perfect matchings and mirror these with all states off. All size requirements hold simultaneously for all sufficiently large $`q`$ because $`K,C,d_K`$ are absolute constants and $`R`$ grows with $`q`$.

This gives one game per team per slot and every pair once in each half with reversed venues. Section 4.1 proves weekend balance. The last slot of the first half comes from the unused cross graph, so none of its pairs occurs in the first slot of the second half. That is the only possible consecutive repetition.

Finally, throughout the two opening slots and the $`8R`$ round slots there are at most $`8h\le q/2+8`$ labels on after each switch opportunity. Both closing slots contribute zero. Each finishing block has two slots with $`\lfloor q/2\rfloor`$ labels on. Equation (2) gives
```math
 D\le 2(8R+2)(q/2+8)+2Cq
 \le(q+17)(q+16)+2Cq.
```
Together with Section 2 this proves $`M(n)=n^2/4+O(n)`$ along the even integers. In particular the minimum average deviation per unordered pair tends to $`1/2`$ slot. With $`C=6\Delta=49290`$ the bound reads $`D\le q^2+98613\,q+272`$, so the linear term is about $`49307\,n`$. This result concerns the sum of deviations and gives no uniform small bound on the worst individual deviation.
