# Exact values of the sieve game

For a finite set $S$ of integers at least 2 let
```math
D_x S=\{y\in S:x\nmid y\},\qquad
G(S)=\operatorname{mex}\{G(D_x S):x\in S\}.
```
Here mex is the least missing nonnegative integer, including
$\operatorname{mex}(\varnothing)=0$. This recursion is well founded
because $x$ itself vanishes. Each value is at most the number of
moves. We allow arbitrary subsets with the induced divisibility order,
even when some divisors are absent.

**Theorem (computer assisted).** Put $`B_n=\{2,\ldots,n\}`$.
The values $(G(B_n))_{n=66}^{76}$ are
```math
(18,19,21,16,17,16,17,16,21,6,1).
```
More precisely, for each $1\le n\le76$, line $n$ of
[openings.txt](openings.txt) is
```math
n,\ G(B_n),\ G(D_2 B_n),\ G(D_3 B_n),\ldots,G(D_n B_n)
```
with no move entries for $n=1$. All winning moves in the requested
range are listed in [extension.txt](extension.txt) after the index and
value. Indeed a zero position has no move to zero, and a positive one
has such a move. Induction from the empty board gives the normal-play
interpretation.

## 1. Reductions

Two elementary consequences of mex will be used repeatedly. No option
has the current value, and every smaller nonnegative value occurs
among the options. These two tests characterize the value. An order
isomorphism of boards preserves the value by induction, since it
identifies the legal moves and restricts to an isomorphism after
each move.

**Fixed points.** Suppose an order-preserving involution $f$ of a
finite poset $S$ has fixed set $F$ downward closed in $S$. Then
$G(S)=G(F)$, where the recursion for a poset deletes the principal
up-set. This is the symmetry of
[Fenner and Rogers, Lemma 2.21](https://arxiv.org/pdf/1505.07416#page=17).
Here is a direct mex proof.

Induct on the size of $S$ and write $g=G(F)$. Playing a fixed
point $x$ leaves an invariant subset with fixed points $D_x F$,
still downward closed. By induction these moves in $S$ have exactly
the values of moves in $F$, hence cover every value below $g$ and
avoid $g$. If $f(x)\ne x$, the points $x,f(x)$ are incomparable,
since applying $f$ to either strict comparison would imply the opposite one. So after
$x$ we can still play $f(x)$. Neither deletion touches a fixed
point by downward closure. Their combined result is invariant, has
fixed set $F$, and has value $g$ by induction. Consequently the
position immediately after $x$ cannot have value $g$. This proves
both mex tests, including the case of no fixed points.

**One isolated point.** Let $T(v)$ exchange $2j$ and $2j+1$
for every $j\ge0$, equivalently flip the low bit. Adding a point
incomparable with every old point changes $g$ to $T(g)$.
Induct on the old board size. The options now have value $g$
(removing the new point), or $T(v)$ for old option values $v$.
None equals $T(g)$. For $`m<T(g)`$ other than $g$, one has
$`T(m)<g`$. For even $g$, such an $m$ is in a strictly earlier
pair. For odd $g$ the same holds since $T(g)=g-1$. Thus the old
option of value $T(m)$ supplies $m$. The conclusion follows,
including when the old board is empty. In particular 67, 71 and 73
give low-bit flips from their predecessors.

## 2. Partition of the labels

Use the universe $U=B_{76}$ and take cutoff $c=5$ for the checker
or $c=7$ for the producer. The **base** comprises labels having all
prime factors at most $c$. For every prime $p>c$ up to 76 form a
group of labels $pi\le76$, indexed by positive cofactors $i$.
Groups are disjoint since $7\cdot11=77>76$. In particular 49 is
in just the 7-group when $c=5$, with cofactor 7. For a subset the
**profile** of a group is the set of its occupied cofactors.

* A base point $d$ divides $pi$ exactly when $d\mid i$,
  by coprimality.
* No group point divides any base point or any point in another
  group. Within a group, $pi\mid pj$ exactly when $i\mid j$.

These facts describe every comparison. They apply unchanged after
any deletions. Therefore two groups with the same nonempty profile
can be interchanged by matching equal cofactors. The involution
fixes exactly the rest of the board, a down-set because all multiples
of a group point remain in its group. Section 1 permits deletion of
both groups. Repeating leaves one copy of each profile of odd
multiplicity. Any injective reassignment of the surviving profiles
to group names with room for their cofactors is an order isomorphism.
No board value depends on which such assignment is used.

Crucially, this preserves the **value**. It need not preserve the
full set of option values. For instance two isolated points have a move
to value 1, while the empty board has no moves. Both programs take each requested opening
on the original board *before* reducing its result.

## 3. Independent verification algorithm

[check.cpp](check.cpp) suffices for the main theorem. It takes no
input apart from the certificate file names. It computes reference
rows before opening the files. The following specifies its replay.

1. Use $c=5$. Generate the primes by trial division. Form a bitset
   of all multiples up to 76 for every label. Deletion in either
   component is bitset difference with this literal set. Split a
   board into its base part $A$ and remainder $H$.
2. To normalize $H$, encode each nonempty profile $P$ by
   $\sum_{i\in P}2^{i-1}$. Sort these integers, discard matching
   adjacent pairs, and assign the surviving codes in decreasing order
   to primes in increasing order, retaining the actual labels in the
   new bitset. Call the result $R(H)$. This includes codes for
   singleton primes. The largest cofactor is at most 10. Sorting by
   code also puts largest occupied cofactors in nonincreasing order.
   For the $k$-th surviving code with maximum cofactor $m$, at
   least $k$ original primes accommodated $m$ or more. Thus the
   $k$-th smallest prime in the group list also has room for $m$.
   The program checks the capacities as it packs. This normalization
   is idempotent and, by Section 2, preserves the value with *any*
   base part.
3. Enumerate base subsets by depth-first recursion starting at the
   full base, closing under deletion by every present base label.
   This contains each queried base part. For example, remove labels
   larger than $n$ in descending order to obtain the base of
   $B_n$, then apply the requested move if a base move. A group
   move cannot change the base. Enumerate normalized remainders
   starting at those of all queries (roots and original children).
   Close under deleting each present group label followed by
   normalization. Also close under deleting multiples of each base
   label with any group multiple in $U$, again normalizing.
   Skip unchanged remainders in the recursion. Every strict step
   reduces cardinality. Both enumerations assign indices after the
   recursive calls, so a changed component goes to an earlier index.
   Key comparisons use the full bitsets.
4. Use all pairs of these lists, outer loop on remainders. Write
   $V(H,A)$ for the entry at a normalized remainder and base.
   Its recurrence is
   ```math
   V(H,A)=\operatorname{mex}\Big(
   \{V(R(D_y H),A): y\in H\}\ \cup
   \{V(R(D_x H),D_x A): x\in A\}\Big).
   ```
   In code, the first set is accumulated for a whole row using
   `lo` and `hi`. For the second, `dest[x]` selects the row and
   `s.dest` selects the earlier base index. When a base move
   leaves the remainder unchanged the row is the current row.
   A move in $H$ always changes the row. Hence all reads are
   of earlier entries. Two 64-bit words cover the possible mex
   inputs and a byte holds the result, since the board has at most
   75 points. Multiplication of table dimensions is not used for
   indexing here. Each row has separate storage.
5. By induction in this order the entry is $G(H\cup A)$.
   Indeed every move is in exactly one of the two components,
   and each normalized successor has the value of the actual
   successor. Taking the mex proves the step. This argument
   works even for product cells that never arise in play from any
   $B_n$.
6. For each requested subset $S$, read $V(R(H),A)$ using its
   two parts. Verify the exclusion and attainment tests at the
   original roots and compare the resulting entire text byte for
   byte with the certificate, including the final newline and EOF.

The replay ran with 272,328 remainders by 14,814 base subsets.
It accepted all 76 rows. In particular it checked the values *inside*
the option lists, beyond what their mexes alone imply. Run
`make verify` for this computation and the independent Python audit.
The latter also evaluates the unreduced recursion through 27, checks
the mex of every row, and tests that the summary selects exactly
the zero-valued options. For the mutation test see [RESULT.md](RESULT.md).

## 4. Separate computation that produced the certificate

[solve.cpp](solve.cpp) uses $c=7$, so now the 7-group of the
checker belongs to the base. Every large-prime cofactor is at most
6 since $11\cdot7>76$. Use a six-bit profile and a 64-bit word
with one bit for each possible profile code. Empty profiles are
ignored. Inserting a profile toggles its bit by Section 2. A
surviving profile $`\{1\}`$ is an isolated point. Record it as a
separate bit that applies $T$ to a lookup, storing only the
table without that bit.

Enumerate all down-sets of the new base. At the least remaining
candidate, either reject it and all its multiples or keep it and
continue without that candidate. Every included label thus has
all its base divisors, and a given down-set uniquely determines
the branch choices. Roots and their descendants have this property.
Sort masks numerically, so deleting any present base point goes to
an earlier row.

For the profile words start from all queries. For each cofactor $i$
in a particular surviving profile $P$, a local move replaces $P$ by
$`\{j\in P:i\nmid j\}`$. A base move $d\le6$ acts by that same
filter with $i=d$ on *every* profile, and larger base moves
leave all profiles unchanged. In each case toggle in the resulting
nonempty profiles and detach the isolated bit. These are exactly
the effects proved in Section 2. A changed word before detachment
is numerically smaller, since every changed profile strictly
decreases in code or vanishes and the largest changed input bit
is lost. Detachment can only decrease it further. Generate the
closure under these actions recursively, indexing dependencies
first and recording the bit to flip on each lookup.

Loop over base rows and then profile words. For each cell mark the
values of all its base moves (earlier rows) and local moves (earlier
words in this row), applying any recorded flip to the respective
child. Take the first unmarked index. The bound checked in the
producer is base size plus local move count at most 62 per cell.
This bounds each stored value by 62, so even after a flip all marks
fit in a 64-bit word. As in Section 3, induction gives the actual
value of the represented subset. Equivalently one can regard each
word as a family of abstract disjoint groups with comparisons as in
Section 2. The base can be combined with any such family since the
comparison rules make sense without divisor closure.

The producer used 1,370,162 base rows by 1,522 profile words. The
original roots and their labelled children were queried separately.
The resulting [certificate](openings.txt) reproduced byte for byte
and passed Section 3. This completes the finite computation.
