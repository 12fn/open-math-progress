# Prefix certificates for multinomial Sidon numbers

## Question and convention

Felix Huber, [*Large Sidon Subsets and Pair-Sum Multiplicities of Distinct Multinomial Coefficients*, arXiv:2608.02667v2, §14.4, p. 22](https://arxiv.org/pdf/2608.02667v2#page=22), asks

> **Question 14.3.** Determine $s(17)$ and compute further exact values.

Use §§1–2 of the same paper. Let $\mathcal M_n$ consist of the **distinct** integers
$$
  n!/\prod_{j=1}^t p_j!, \qquad
  p_1\ge\cdots\ge p_t\ge1,\quad \sum_j p_j=n.
$$
A subset is Sidon if $x+y$ is injective on its pairs $x\le y$. In particular, the pair $(x,x)$ participates. Let $s(n)$ be the maximum size of such a subset.

**Theorem (computer-assisted).** In this convention,
$$
(s(17),s(18),s(19),s(20))=(96,119,134,160).
$$
Each equality follows from the explicit witness and the exhaustive exclusions below. [README.md](README.md) links the files and gives replay commands.

## How the checkers obtain the universe

Sorting any ordered composition preserves its factorial product. If $D(t)$ denotes the set of possible denominator products for total $t$, we have $D(0)=\{1\}$. The upper checker computes these sets by starting with only the entry at zero populated. For each part size $p=1,\ldots,n$ it updates, in **increasing** order of $t=p,\ldots,n$,
$$
 D(t)\gets D(t)\cup\{p!\,d:d\in D(t-p)\}.
$$
After the pass for $p$, these are exactly the products for parts at most $p$. A partition either omits $p$ or loses one $p$ to become an already processed partition at $t-p$. Conversely every addition is made by appending a $p$. Division into $n!$ and reversal of the sorted denominator order give strictly increasing values. The divisions are exact by the multinomial identity, or by counting ordered allocations of $n$ labeled objects into labeled boxes with the given occupancies. Every intermediate product for total $t$ is at most $t!$. For $n\le20$, even $2\cdot20!<2^{64}$. The upper checker uses unsigned 64-bit arithmetic for these quantities and only takes differences in increasing order.

The lower checker independently builds $V_0=\{1\}$ and
$$
 V_t=\bigcup_{i=1}^t {t\choose i}V_{t-i}.
$$
Indeed, separating a first part $i$ gives exactly this factorization. Induction generates all ordered compositions, hence all desired values with the same repetitions removed.

## Collisions and positive differences

Write the coefficients in increasing order as $v_0,\ldots,v_{N-1}$. A collision of two different sorted pairs can always be written
$$
 v_x+v_z=v_a+v_y,\qquad x<a\le y<z.
$$
To see this, the smaller summands of the two sorted pairs must differ, so orient them with the smaller first. The larger summands then have the reverse strict order. This includes $a=y$. Equivalently $v_z-v_a=v_y-v_x$, a repeated positive difference. Conversely, two different pairs with the same positive difference have different left endpoints. Orienting the left endpoints increasingly orders their right endpoints increasingly too. Rearranging gives two equal sums, with the outermost endpoints paired together, hence a nontrivial collision.

The lower certificate is an explicit list. The Python checker checks its length, distinctness, membership, and all positive differences, using arbitrary-precision integers. The Lean lower proofs use explicit partitions and a check of all sorted pairs including the diagonal.

## Upper certificate

All four certificates use the full increasing list as a single block. Each `.ub` file has one integer per prefix, in order of increasing length. Its entries are proposed **upper** bounds. A jump may occur earlier than necessary. This slack lets the certificate producer avoid an expensive exclusion at one prefix if it can still prove the final bound.

For a block with $N$ values, the certificate gives integers $r_1,\ldots,r_N$, with $r_0=0$ implicit and $r_i-r_{i-1}\in\{0,1\}$. The intended assertions are that at most $r_i$ values can be selected from the first $i$. Let $U=r_N$. Put $b_0=0$, take $b_j$ to be the first position **counted from one** where $r_i=j$ for $1\le j\le U$, and set $b_{U+1}=N+1$.

**Inductive claim.** Every Sidon choice of $j$ indices needs at least $b_j$ positions, i.e. its largest index is at least $b_j-1$ for $j>0$.

These claims through $U+1$ imply all stated prefix bounds. If $r_i=h$, then $i<b_{h+1}$. Any larger choice from the first $i$ would contain an $(h+1)$-set in fewer positions than $b_{h+1}$.

The empty case is immediate. For $k=1,\ldots,U+1$, assume the claims at all smaller cardinalities. Search for a violating $k$-set in decreasing index order. If it exists, its largest index $x$ must satisfy
$$
 b_{k-1}\le x\le b_k-2.
$$
The left inequality follows because the other $k-1$ indices fit in the first $x$ positions. The right one expresses the violation. After fixing this largest index, suppose $j>0$ indices remain to be chosen below index $e$. Their largest $x$ must satisfy
$$
 b_j-1\le x<e,
$$
by the already proved claim for $j<k$. Try every index in this range. Reject a choice only when adding it completes a collision within the already chosen indices and this new index. Recurse with $j-1$ below $x$. The top loop and every recursive loop are finite, and the number of elements still needed decreases.

Any violating Sidon set would thus survive along the path spelling out its indices, all the way to the success return. Exhausting the search without success proves the claim for $k$. For $k=U+1$ this proves that even the full list is too short to contain a Sidon choice of that size. A set larger still would contain a subset of size $U+1$. Thus the whole block has maximum at most $U$. This proof only needs the upper inequalities, with no assumption that a jump in the file is attained.

## Replay details

In `check_upper.cpp`, `step` makes the top call to `possible` with exclusive end $b_k-1$ and inclusive lower limit $b_{k-1}$. Subsequent calls use the second range above. Lengths, indices and loop limits fit in ordinary signed integers. The checker computes its own constraints using a map keyed by positive differences. When it encounters $v_b-v_a=v_y-v_x$ with $x<a$, it indexes the support by its least index $x$. The other indices are $a,y,b$, with $b$ the largest. If $a>y$, the same support is also generated by $v_a-v_x=v_b-v_y$, so the long-span case may keep just the orientation $a\le y$.

At the trial of $x$, bit $i-x-1$ of the word `chosen` records selection of index $i$ for $x<i\le x+64$. Moving the trial one position lower shifts the word left, introducing a zero. Recursing on an accepted $x$ shifts and introduces a one. Bits falling out of this unsigned word are still tracked by the `selected` array, which is set on descent and restored on unsuccessful return. The word starts at zero. No restoration is needed on a successful return because that aborts verification.

For each support with $b-x\le64$, form the OR of the bits for $a,y,b$. Repeated indices require a single bit. A collision occurs exactly when the resulting mask is a subset of `chosen`. The checker tests up to 64 such masks simultaneously. Entry `allow[p][q]` has bit $j$ set just when byte value $q$ contains all bits required in byte $p$ of mask $j$. Intersecting the eight entries addressed by the eight bytes of `chosen` leaves precisely the completed masks. Unused bits start at zero. Additional short masks are tested individually, and all remaining supports are tested directly in `selected`. The bit shifts constructing masks range from zero to 63.

As a separate check, `check_tables.cpp` takes the actual table generated for each order. For a fixed bit of the lookup result and a fixed byte position, the required byte mask equals the bitwise AND of all accepted byte values. Indeed, every accepted value contains the mask, and the mask itself is accepted. A live column must accept 255 at every byte position, while an unused column must never accept. The audit recovers each mask and tests every entry against this description, also checking unused columns. It decodes the masks and the remaining explicit tests into sorted quadruples of indices, duplicating the inner index for a triple. It requires equality of this set with the one obtained by directly grouping all unordered pairs, including equal pairs, by sum. The audit is auxiliary to the proof of the bit operations.

The parser starts the threshold array with zero. Its length minus one is the previous prefix bound. An increment appends the new threshold after `step` succeeds. The final `step` uses the extra position $N+1$, so there is no unchecked tail even when the last jump occurs at $N$.

The optional `check_parallel.cpp` reads the entire threshold array first. For each $k$ a worker supplies exactly $b_0,\ldots,b_{k-1}$ to the same `step` with argument $b_k$. Each worker has its own search state. The atomic counter issues successive distinct $k$ starting at one. Acceptance requires $U+1$ successful steps and no exceptions. The workers prove the implications in arbitrary order. Strong induction then applies in increasing order of $k$.

The serial verifier can also accept disjoint consecutive blocks, using local indices and summing the bounds. A Sidon set restricts to one in every block. This option is unused in the theorem.

## Concluding computation

For each row, `check_lower.py` accepts the indicated number of distinct values from the corresponding `.txt` file. The number of positive differences it verifies equals $\binom{U}{2}$. The exhaustive upper replay accepts the corresponding `.ub` profile, including its final step. The table records these tests.

| Order | Values | Witness size | Distinct differences | Last threshold $b_{U+1}$ | Excluded size $U+1$ |
|---:|---:|---:|---:|---:|---:|
| 17 | 193 | 96 | 4,560 | 194 | 97 |
| 18 | 243 | 119 | 7,021 | 244 | 120 |
| 19 | 296 | 134 | 8,911 | 297 | 135 |
| 20 | 366 | 160 | 12,720 | 367 | 161 |

The lower check realizes $U$ and the upper check excludes $U+1$ in each row. This proves the theorem.

## Discovery versus verification

The search generates values by recursive enumeration of nonincreasing partitions and groups pairs, including repeats, by **sum**. It removes supports containing a smaller forbidden support. Every nontrivial support has size three or four, so testing deletions of one vertex suffices. To extend a prefix with known maximum $h$, only a set of size $h+1$ using the new last index could raise it. The search can use a heuristic witness for this increase or do a depth-first search with previous prefix bounds. The search code uses absolute index residues for its short masks.

At order 20, the profile after position 165 was proposed by local searches and sampling subtree sizes. A costly prefix could receive a deliberately early increment. These estimates could in principle produce a false profile, which would be rejected in the replay. The independent replay rebuilds the ordered list from scratch and verifies each claimed threshold.

The ancillary data in `certs/instances.txt` are checked by `check_data.py`. This program forms the support of each pair of equal positive differences by taking the union of their endpoints. By the collision equivalence these are precisely the forbidden supports. It keeps all triples and those quadruples with no forbidden triple. It reports the order, universe size, size of the union of these minimal supports (active values), and the number of minimal supports. None of these statistics are inputs to the exclusion search.
