# The twelfth partial quotient of misère 0.76

## Statement and conventions

Let $H_n$ be a heap of $n$ tokens, with $H_0$ the empty position. Write $A_s$
for all finite sums of $H_1,\ldots,H_s$, allowing repetitions with no bound.
Two positions in $A_s$ are equivalent if adding any one common position in
$A_s$ gives the same outcome for both. Write $Q_s$ for the resulting quotient,
with addition induced by disjoint sum and the losing classes marked.
These conventions follow [Plambeck and Siegel, pp. 5 and 8–10](https://arxiv.org/pdf/math/0609825#page=5).

**Theorem.** $|Q_{12}|=\aleph_0$. For all positive integers $m,k$,

$$
 H_1 + m H_7 + k H_{12}\text{ is P}\quad\Longleftrightarrow\quad k\le m.
$$

In fact we give the P predicate and an equality test for all of $Q_{12}$.
The last finite partial quotient of this game occurs at cap 11.

The proof of the P predicate below uses two finite arithmetic checks. We give
the reduction, the entire strategy table, and exhaustive pseudocode. The
standalone implementation is [check_rule.py](check_rule.py). Independently,
[Lean](lean/Result.lean) proves the predicate on unbounded counts by arithmetic
reasoning on the legal splits and strategy cases. The separate 56-row computation
in the last section is unnecessary for the infinite theorem.

## The game and a candidate predicate

The octal digits 7 and 6 permit exactly these replacements of one heap $H_n$
by $H_u+H_v$, taking $0\le u\le v$ to ignore order.

* $n=u+v+1$.
* $n=u+v+2$ and $u+v>0$.

Indeed, the three bits allow zero, one and two surviving heaps respectively.
No other removal is allowed. The total token count decreases strictly.
The player to move wins at the empty sum under misère play. Thus a P-position
is a nonterminal position all of whose options are N. Every nonempty position
has a move removing one token.

Use the following additive map $w$ into seven nonnegative counts, in the order
$(a,b,c,e,h,i,j)$. A letter in the table contributes one in that coordinate.
A dash contributes zero.

|heap|1|2|3|4|5|6|7|8|9|10|11|12|
|---|---|---|---|---|---|---|---|---|---|---|---|---|
|$w$|a|–|b|ab|c|a|e|b|ab|h|i|j|

Put $w(0)=0$ as well. Every vector occurs, using sizes $1,3,5,7,10,11,12$.
We assume no game identities in choosing this map.

Write $d=e-j$ as a signed integer and define the three-bit string

$$
 T=(a+i,\ b+c+h,\ b+e+j)\pmod 2.
$$

Define a mark $L$ by taking the **first applicable row** of the table.

|Condition|Mark exactly when|
|---|---|
|$b=c=h=0$, $i=0$, and either $d\ge0$ or $(e,j)=(0,1)$ | $T\in\{100,101\}$ |
|$b=c=h=0$, $i=0$ (remaining cases) | $T=000$ |
|$b=c=h=0$, $i>0$ | Either $T=000$ and $[d\le-2\ \text{or}\ (e=j=0,\ i\ge2)]$, or $T=101$ and $[d>0,\ e\ge2]$ |
|$b=h=e=j=0$, $c>0$, $i=1$ | $T=010$ |
|All other cases|$T=000$|

In particular the zero vector is unmarked. Only the parity of $a$ matters.

## Verification of the mark

Let $M$ comprise the allowed triples $(n,u,v)$ above with $1\le n\le12$.
For each triple let
$\delta(n,u,v)=w(u)+w(v)-w(n)$. The following table gives candidate replies
as triples, indexed by the current $T$. Each source in this table contributes
a single letter. A reply can be tried if the vector has that letter.

|$T$|Triples $(n,u,v)$|
|---|---|
|000| (12,0,11) (11,2,7) (7,0,6) (1,0,0) (5,2,2) |
|001| (7,3,3) (12,3,8) (5,0,3) (10,0,8) |
|010| (7,1,4) (12,1,9) (10,4,4) (5,2,2) (5,1,2) |
|011| (12,0,10) (7,0,5) (3,0,2) (11,0,9) (3,0,1) |
|100| (11,5,5) (1,0,0) |
|101| (7,0,6) (12,0,11) (11,2,7) (5,0,4) (10,0,9) (7,1,5) |
|110| (7,2,4) (12,2,9) (11,0,10) (5,1,2) (10,2,6) (5,2,2) (10,2,7) |
|111| (12,1,10) (7,1,5) (3,0,1) (11,1,9) (3,0,2) |

**Realization.** For sizes other than 1 and 3 in this table, the letter
can come only from that size. For the two shared letters the following
substitutions work. Each entry gives the actual pair $(u,v)$ to leave.

|requested|actual size 1|3|4|6|8|9|
|---|---|---|---|---|---|---|
|$(1,0,0)$|$(0,0)$|–|$(0,3)$|$(2,2)$|–|$(0,8)$|
|$(3,0,1)$|–|$(0,1)$|$(1,1)$|–|$(0,6)$|$(1,6)$|
|$(3,0,2)$|–|$(0,2)$|$(1,2)$|–|$(1,6)$|$(2,6)$|

For each nondash entry the actual move is legal and its change agrees with
the requested change modulo 2 in $a$ and exactly in the other six coordinates.
For example, replacing an 8 by 1 and 6 removes a $b$ and adds two $a$'s.
Consequently any successful reply in the first table can be realized in
every position with the stated aggregate counts.

**Finite reduction.** The following two assertions suffice for every vector $x$.

1. If $L(x)$, then for every $(n,u,v)\in M$ with $x\ge w(n)$ componentwise,
   $L(x+\delta(n,u,v))$ is false.
2. If $x\ne0$ and $L(x)$ is false, at least one triple in the row $T(x)$
   has $x\ge w(n)$ and $L(x+\delta(n,u,v))$ true.

Here is a reduction to a fixed box which preserves the truth of each individual
test in these assertions. For $a,b,c,h,i$ use thresholds $1,2,2,2,3$ respectively.
Keep a coordinate below its threshold unchanged. At or above threshold $r$,
replace the coordinate by $r$ or $r+1$ with the same parity. For the pair
$(e,j)$ use the following procedure.

* Write $q=\min(e,j)$ and $s=|e-j|$. Keep the order of the two entries.
* Replace $q$ by $\min(q,3)$. Keep $s$ if $s<4$, and otherwise use 4 or 5
  with its parity. Rebuild the ordered pair from that minimum and gap.

Every coordinate of a change is at least $-1$, since a source contributes
at most one of each letter. The absolute change in $d$ is at most 2.
Indeed, only 7 and 12 supply $e$ and $j$, no 12 can be created and at most
one 7 can be created. The zero change also satisfies these bounds.

The reduction preserves zero versus positive before moving, hence the
zero-vector and eligibility tests. Before and after any eligible change,
the three parities are preserved, since only the parity of $e+j$ matters
for this pair. For $b,c,h$ the zero tests are preserved even after a
decrement, and for $i$ the values 0, 1 and the range $\ge2$ stay distinguished.
Each of $e,j$ originally below 3 is unchanged, and each originally at least
3 remains at least 3 before the move. This protects all tests for 0 and 1
in the pair after the change. Finally $d$ is either unchanged by reduction
or has the same sign and magnitude at least 4 in both versions. In the
latter case even after the change both versions lie in the same one of
$d\le-2$ and $d\ge2$. This preserves every comparison in $L$. We need no
bound on the number of successive reductions or on the length of play.

**Finite verification.** The following exhaustive loops give no failure. All
ranges in this pseudocode include their endpoints. The input tables are the
ones printed above, supplied electronically in [strategy.txt](certificates/strategy.txt).
The checker also generates $M$ from the two removal rules, verifies membership
and the unit source of each reply, checks the change bounds and checks
realizability for every possible supplying heap.

```text
for (a,b,c,e,h,i,j) in [0,2] × [0,3] × [0,3] × [0,8] × [0,3] × [0,4] × [0,8]:
    x = (a,b,c,e,h,i,j)
    if L(x):
        for (n,u,v) in M:
            if w(n) <= x and L(x + delta(n,u,v)): fail
    else if x != 0:
        found = false
        for (n,u,v) in replies[T(x)]:
            if w(n) <= x and L(x + delta(n,u,v)): found = true
        if not found: fail
```

The check covers 77,760 vectors and the move set has 77 triples. Run
`systemd-run --user --scope -q -p MemoryMax=6G python3 check_rule.py certificates/strategy.txt`.
There is also a different proof of the two required game properties in
Lean. The theorem `safe` treats all actual moves on an arbitrary rest of
the position. The eight `cover` lemmas exclude failure of all the displayed
replies by integer arithmetic, and `covered` uses actual heaps to implement them.

**Induction.** At the empty sum the mark correctly gives N. If a nonempty
sum has zero vector, it consists entirely of 2-heaps. Replacing one by a
1-heap gives the marked vector $a=1$ with all other counts zero. In every
other nonempty unmarked position assertion 2 and realization give a move to
a marked position. In every marked position assertion 1 excludes all moves
to marked positions, since an actual source necessarily fits. Induction
on the total number of tokens now proves $P(X)\iff L(w(X))$ for every $X\in A_{12}$.

## Infinitely many classes and the cutoff

In $H_1+mH_7+kH_{12}$ with $m,k\ge1$ we have $a=1$, $e=m$, $j=k$,
$b=c=h=i=0$. The first row of the predicate applies exactly when $k\le m$,
and then marks the position. Otherwise the first parity bit prevents marking.
This proves the stated equivalence. In particular, for $1\le m<m'$ the
test $m'H_{12}$ distinguishes $H_1+mH_7$ from $H_1+m'H_7$. All these rows
are in different classes and the set of finite positions is countable.
Hence the order is exactly $\aleph_0$.

This family works unchanged at every higher cap, and in the full game.
No follower of a tested sum uses a larger heap. Thus each of those quotients
also has order $\aleph_0$. At caps at most 11, $j=0$ even after any allowed
addition. In this case the predicate depends just on the parities and the
counts truncated at 2, meaning $t\mapsto\min(t,2)$, of the other coordinates.
These data are preserved under common addition in the sense that equality
of the data persists. They have finite range, so all such partial quotients
are finite. This proves the cutoff without using any previous quotient size.

## An exact equality test for $Q_{12}$

Here are complete invariants of a class. Use indicator bits for the conditions
in this list.

* Always retain $T$ and the three bits
  $R_0,R_1,F$ where $R_k$ means $b=h=e=j=0$ and $i=k$, and $F$ means
  $b=c=h=0$.
* When $F$ holds also retain the signed integer $d$ and four bits
  $[i=0]$, $[(e,j)=(0,0)]$, $[(e,j)=(1,0)]$, $[i=0\text{ and }(e,j)=(0,1)]$.

**Claim.** Two positions are equivalent exactly when the listed data agree.
Consequently the realized data give the quotient itself, with addition
performed on any vector representatives and then reading off the data.
The P-portion is given by the mark. Every seven-vector can be represented
by actual heaps, so contexts below can be specified by their counts.

**Sufficiency.** The data determine $L$. Outside $F$ the only exception to
the ordinary $000$ rule is $R_1$. Within $F$, if $i>0$ and $e=j=0$,
the test $i\ge2$ amounts to failure of $R_1$. When $d>0$ the sole obstruction
to $e\ge2$ is $(e,j)=(1,0)$. All other tests can be read off immediately.

Equality of the data persists after adding a fixed vector. Parities add
modulo two. The new $F$ requires $F$ on both summands. The new $R_0$
requires two $R_0$'s, and the new $R_1$ requires one $R_0$ and one $R_1$.
If $F$ persists, differences add, and zero conditions on nonnegative
counts require zero on both summands. For the flag $(1,0)$ one needs
$(1,0)$ and $(0,0)$ in either order. For the final flag one needs $i=0$
on both summands and pairs $(0,1)$ and $(0,0)$ in either order. All of
this is determined by the retained data. Thus every added context gives
equal outcomes.

**Necessity.** Suppose vectors $x,y$ agree in outcome after all additions.
In the tests below, unmentioned coordinates of a context are zero. Setting
the final first bit to either desired value always uses an addition of zero
or one to $a$, taking account of any added $i$.

1. We can add a context of any prescribed three parities with a positive
   $h$ coordinate, by using $a,h,j$ and choosing 2 for a required positive
   even $h$. Take the parities of $x$. Its resulting mark forces all three
   parities of $y$ to match. Thus we can set the final first bit simultaneously.
2. Suppose $R_k(x)$ with $k=0$ or $1$. Add $1-k$ to $i$, a positive
   count to $c$ making the middle bit zero, and set the first bit to zero.
   Both sums have $T=000$ and positive $c$. The sum from $x$ is unmarked
   because of $R_1$. For the other sum to be unmarked also requires
   $R_1$, hence $R_k(y)$. Reverse the roles for the converse.
3. Suppose $F(x)$. Add 2 to $i$, and positive counts to both $e,j$
   making the difference of the sum from $x$ zero. Set its first bit
   to zero. Both sums have $T=000$. The sum from $x$ is unmarked because
   the pair is positive with zero difference. The other sum must have $F$
   as well, since $R_1$ is impossible. By symmetry $F$ agrees.
4. Assume $F$ for both. Their differences have equal parity. If unequal,
   apply the preceding test to the larger difference. The smaller becomes
   at most $-2$, so that sum is marked, a contradiction. With differences
   equal, again make both differences zero by adding positive counts to
   both $e,j$, this time leaving $i$ unchanged and setting the first bit
   to one. The mark is now equivalent to $i=0$.
5. For the remaining flags only a few boundary cases need testing. At
   $d=0$, add 2 to $i$ and set the first bit to zero. The mark detects
   $(0,0)$. At $d=1$, add 2 to $i$ and set the first bit to one. The
   mark detects failure of $(1,0)$. At $d=-1$ with $i=0$, leave $i$
   unchanged and set the first bit to one. The mark detects $(0,1)$.
   Outside the corresponding cases the respective flags are false.

This proves necessity and the claim. Lean's `classification` proves the same
equivalence for actual quotient elements.

## A separate finite check with small positions

Let $S$ consist of the positions in $A_{12}$ with at most five heaps and
total weight at most 38. The matrix $(P(X+Y))_{X,Y\in S}$ has **exactly 56**
distinct rows. In particular the 56 positions in [small.txt](certificates/small.txt)
are pairwise separated already by the 19 columns in that file.
Yet $S$ represents **exactly 57 classes** in $Q_{12}$.

In fact $3H_7$ and $5H_7$ have identical rows on $S$. To see this by hand,
any added $b,c,h$ taking the sum outside $F$ leaves only the ordinary
parity test, as $e$ stays positive. Within $F$, a test in $S$ adds at
most three 12-heaps. Thus both differences stay nonnegative. For $i=0$
the first row of the predicate applies to both. For $i>0$ only a positive
odd difference can give P, subject to the same first parity bit, as
$e\ge3$. A nonnegative odd difference is automatically positive. The two
outcomes agree in all cases. Adding $H_1+4H_{12}$ instead gives N and P
respectively by the theorem. The extra test has weight 49.

Here are details of the independent computation in [check_small.cpp](check_small.cpp).
The square of $S$ needs weight at most 76. The two further sums for
the extra test bring the maximum to 84. The universe up to that weight
with the same heap cap is closed under moves. The checker enumerates
multiplicities in increasing lexicographic order, starting with size 12 as
the most significant coordinate. Each move lowers the entry for its source
and leaves all larger entries fixed. Thus the checker can apply misère
recursion using only earlier answers. It directly tests the octal bit for
the number of nonempty parts of each remainder. No projection or inferred
identity is used.

For indexing, let $C(k,t)$ count the vectors using sizes through $k$ with
weight at most $t$. For $t\ge0$ we have $C(0,t)=1$ and for $k\ge1$

$$C(k,t)=C(k-1,t)+[t\ge k] C(k,t-k),$$

taking a negative budget to give zero. This splits off one copy of $k$
when present. Given the residual budget $t$ when visiting coordinate $k$,
the number of completions with that coordinate smaller than the specified
multiplicity $n_k$ equals $C(k,t)-C(k,t-kn_k)$, by deleting the prescribed
copies from every completion having at least that many. Sum these differences
and decrease the budget at each step to obtain the zero-based rank. The
checker checks the rank against the enumeration counter at each position.

The enumeration gives 43,038,713 outcomes and $|S|=5,004$. The checker
compares every certified entry, tests the 56 signatures for distinctness,
then builds every full row on $S$ and counts distinct bit strings by exact
comparison. It also checks that the first member of the extra pair is
among the representatives, that the two rows agree on all of $S$, and
that the extra test separates them. This gives the lower bound of 57.

For the matching upper bound, [check_classes.py](check_classes.py)
starts with the empty list, records its class data and recursively appends
one heap no smaller than the last, visiting every prefix while respecting
the weight and length limits. This enumerates $S$ once, since each
nonempty sorted list has a unique prefix obtained by dropping its last
term. The checker compares the data of every visited position to those
of the 56 listed rows together with $5H_7$. All are covered. Sufficiency
of the invariant proves the upper bound even with arbitrary added contexts.
See [README.md](README.md) for the replay and negative controls.
