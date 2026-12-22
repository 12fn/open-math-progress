# The largest cyclic block-free window at order 21

**Theorem.** For every Steiner triple system on 21 points and every
circular ordering of its points, some seven consecutive positions contain
a block. There is a Steiner triple system on 21 points with a circular
ordering in which every six consecutive positions are block-free.

A Steiner triple system is a family of three-element subsets (blocks)
in which every pair of distinct points belongs to exactly one block.
A window of length $k$ consists of the positions $s,s+1,\ldots,s+k-1$
modulo 21. An ordering is cyclically $k$-good when no such window
contains a block. This is the cyclic version considered by
[Erskine and Griggs, §4, p. 8](https://arxiv.org/pdf/2204.02732#page=8).

## The gap criterion

The three clockwise gaps between successive points of a triple are
positive integers summing to 21, measured in steps. Write them in nondecreasing
order as $a\le b\le c$. The shortest window containing the triple has
length $22-c$. Indeed, follow the complementary arc of a largest
gap. It takes $21-c$ steps and includes both endpoints. Conversely, trim any containing window
until its first and last positions are in the triple. The omitted arc
between these two points is one of the gaps, so the trimmed window
spans at least $21-c$ steps.

## Why seven fails

Label the points by their positions in the proposed ordering. Give
each unordered pair the following weight according to its shorter
circular distance $d$.

| $d$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $w(d)$ | −8 | −7 | −5 | −3 | −1 | 1 | 8 | 6 | 4 | 4 |

Every distance occurs 21 times. For fixed $1\le d\le10$, the pairs
$`\{i,i+d\}`$ as $i$ runs modulo 21 are distinct, since $2d$ is nonzero
modulo 21, and they exhaust the pairs of that distance. Hence the total
weight of all pairs is
```math
21\sum_{d=1}^{10} w(d)=21(-1)=-21.
```

**Claim.** Every triple that fails to fit inside seven consecutive positions
has nonnegative total weight on its three pairs.

For such a triple, $c\le14$ by the gap criterion. Also $c\ge7$ by
averaging, and $b\le10$ since $a\ge1$ and $c\ge b$. The three pair
distances are therefore
```math
a,\qquad b,\qquad d=\min(c,21-c)=\min(c,a+b).
```
In particular $7\le d\le10$ and $d\le a+b$.

* If $b\ge7$, the pairs of distances $b,d$ each weigh at least 4,
  and the third weighs at least $-8$.
* If $b\le6$, the table gives $w(t)\ge 2t-11$ for $1\le t\le6$
  and $w(t)\ge22-2t$ for $7\le t\le10$. Thus
  ```math
  w(a)+w(b)+w(d)\ge (2a-11)+(2b-11)+(22-2d)
  =2(a+b-d)\ge0.
  ```

This proves the claim. In a cyclically 7-good ordering every block
would satisfy the claim. Summing over those blocks would count each
pair exactly once, giving a nonnegative total equal to $-21$. This
contradiction uses no symmetry of the block family.

## Why six is attained

In the natural order of $\mathbb Z/21\mathbb Z$, take all distinct
translates of the following four starters.

| Starter | Shorter pair distances | Clockwise gaps |
|---|---|---|
| $`\{0,1,10\}`$ | $1,9,10$ | $1,9,11$ |
| $`\{0,2,6\}`$ | $2,4,6$ | $2,4,15$ |
| $`\{0,3,8\}`$ | $3,5,8$ | $3,5,13$ |
| $`\{0,7,14\}`$ | $7,7,7$ | $7,7,7$ |

Each distance other than 7 occurs on precisely one pair among the
starters. Its 21 translates cover each pair of that distance once.
The last starter gives the seven cosets of $`\{0,7,14\}`$, each taken
once. Two distinct points have distance 7 exactly when they lie in
the same coset. This proves unique pair coverage at every distance.

All gaps in the table are at most 15, a property preserved by translation.
Each block thus needs at least $22-15=7$ positions. This proves cyclic
6-goodness. A window witnessing failure at seven also witnesses
failure at every greater length when extended from the same start. The maximum over systems and orderings is **six**. ∎

The integer vector comes from the supplied scout lead (unpublished note).
The argument above verifies it directly. Neither a classification of
systems nor a computational assumption enters the proof.
