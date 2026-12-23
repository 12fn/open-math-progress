# Proofs: the domination number of benzenoids

## 1. Notation

L is the infinite honeycomb (the hexagonal lattice). Its *corners* are the vertices, and each has three neighbours in L. Each corner lies in exactly three hexagons, and each edge in exactly two.

Let G be the graph formed by the corners and edges of a finite set of h ≥ 1 hexagons of L. **Any finite set is allowed**, also with holes or in several parts. For a *benzenoid* the set is connected and has no holes. Write

- n and m for the numbers of corners and edges of G,
- $`n_2`$ for the number of corners of degree 2,
- $`n_{22}`$ and $`n_{23}`$ for the numbers of edges with end degrees 2, 2 and 2, 3,
- e for the number of edges that lie in exactly one of the chosen hexagons and have both ends of degree 3,
- γ for the smallest size of a *dominating set*: a set of corners such that every corner of G is in the set or has a neighbour in the set, by an edge of G.

**The degrees.** Each of the three hexagons at a corner v contains two of the three edges at v, and two different hexagons together contain all three. So v has degree 2 in G if it lies in exactly one chosen hexagon, and otherwise degree 3. If v has degree 2, both its edges in G belong to this one hexagon, and they lie in no other chosen hexagon.

## 2. Four labels

**Lemma 1.** The corners of L can be labelled with 0, 1, 2, 3 such that

1. each corner and its three neighbours have four different labels, and
2. in every hexagon two of the three pairs of opposite corners have equal labels, and the third pair has different labels. The third pair has the same direction in all hexagons.

![A piece of the honeycomb. Each corner has a label from 0 to 3, and the corners with label 0 are black. A corner and its neighbours always have four different labels](labels.svg)

*Proof.* Let the hexagons have the centres (q, r), with q and r whole numbers, such that (q, r) is next to (q ± 1, r), (q, r ± 1), (q + 1, r − 1) and (q − 1, r + 1). There are two kinds of corners:

- u(q, r) lies in the hexagons (q, r), (q + 1, r), (q, r + 1),
- d(q, r) lies in the hexagons (q + 1, r), (q, r + 1), (q + 1, r + 1).

Two corners are neighbours if they share two hexagons. So u(q, r) has the neighbours d(q, r), d(q − 1, r), d(q, r − 1), and d(q, r) has the neighbours u(q, r), u(q + 1, r), u(q, r + 1). Give u(q, r) the label q + 2r and d(q, r) the label q + 2r + 3, both modulo 4. With t = q + 2r we get:

| corner | its label | labels of its neighbours |
|---|---|---|
| u(q, r) | t | t + 3, t + 2, t + 1 |
| d(q, r) | t + 3 | t, t + 1, t + 2 |

This is the first statement. The corners of the hexagon (q, r) are, in cyclic order,

u(q, r), d(q − 1, r), u(q − 1, r), d(q − 1, r − 1), u(q, r − 1), d(q, r − 1),

with the labels t, t + 2, t + 3, t, t + 2, t + 1. The opposite pairs have the labels (t, t), (t + 2, t + 2) and (t + 3, t + 1). This is the second statement. ∎

So the corners with a fixed label form a *perfect code* in L: every corner of L is in it or has exactly one neighbour in it, and not both. That such a set exists is Theorem 1 of D. Vukičević and A. Klobučar, Croat. Chem. Acta 80 (2007), 187–191.

**Three labellings.** Turn the labelling by 120° and by 240° around the centre of a hexagon. This gives three labellings. The turn moves the three directions of opposite corners in a cycle. So **every pair of opposite corners of every hexagon has equal labels in exactly two of the three labellings.**

## 3. The theorem

**Theorem 1.** For every finite set of hexagons of L

```math
\gamma\le\frac m2-h-\frac e6 .
```

In particular γ ≤ m/2 − h for every benzenoid, as conjectured by Hutchinson, Kamat, Larson, Mehta, Muncy and Van Cleemput (2018).

*Proof.* We take one of the three labellings and one of the four labels j. Let D be the set of the corners of L with label j. This is done in 12 ways, and each one gives a dominating set of G.

**What is missing.** Start with the corners of G in D. A corner v of G is not dominated by them exactly if v ∉ D and the only neighbour v′ of v in D is not joined to v by an edge of G. Then v has degree 2, and v′ is its third neighbour in L. Conversely, if v has degree 2 and v′ ∈ D, then neither v nor its neighbours in G are in D, by Lemma 1. (The corner v′ may belong to G. Only the edge vv′ is not in G.) So the set U of corners that are not dominated is

U = { v of degree 2 whose third neighbour v′ has the label j }.

**The missing corners form short paths.** Let v and w be in U, joined by an edge of G. Both have degree 2, so the edge lies in exactly one chosen hexagon, and this is the only chosen hexagon of v and of w. So all corners in a connected part of U lie in one chosen hexagon H, and the edges between them are sides of H. By Lemma 1 all four labels occur in H. So H has a corner in D. It dominates itself and its two neighbours in H. At most three corners of H remain, and they are consecutive. So each connected part of U is a path with at most three corners, and its middle corner (or any corner, if there are at most two) dominates the whole path.

**The dominating set.** Take the corners of G in D, and one such corner for each connected part of U. A path has one edge less than corners. So the set has the size

```math
|D\cap V(G)|+|U|-F,\qquad F=\text{number of edges of }G\text{ with both ends in }U.\qquad(1)
```

**The sum over the 12 choices.**

- Each corner of G has each label once in each labelling, so it is in D for 3 of the 12 choices. The sum of |D ∩ V(G)| is 3n.
- In the same way each corner of degree 2 is in U for 3 choices. The sum of |U| is $`3n_2`$.
- Let vw be an edge with both ends of degree 2. It lies in one chosen hexagon H and in one other hexagon H′ of L. The third edges vv′ and ww′ are not in H, so they are in H′. In H′ the corners v′, v, w, w′ are consecutive. So v′ and w′ are opposite corners of H′. They have equal labels in exactly two of the three labellings. So both v and w are in U for exactly 2 choices. The sum of F is $`2n_{22}`$.

So the 12 sizes have the sum $`3n+3n_2-2n_{22}`$, and

```math
\gamma\le\frac n4+\frac{n_2}4-\frac{n_{22}}6 .\qquad(2)
```

**Counting.** The sum of the degrees is $`2m=3n-n_2`$, so $`n+n_2=4n-2m`$.

The h hexagons have 6h sides in total. An edge in two chosen hexagons is counted twice. So the number b of edges in exactly one chosen hexagon is b = 2m − 6h. Each edge with an end of degree 2 is one of them, so $`b=n_{22}+n_{23}+e`$. Count the edges at the corners of degree 2: $`2n_2=2n_{22}+n_{23}`$. The difference is

```math
n_{22}-e=2n_2-b=(6n-4m)-(2m-6h)=6(n-m+h).\qquad(3)
```

We put this into (2):

```math
\gamma\le\Bigl(n-\frac m2\Bigr)-(n-m+h)-\frac e6=\frac m2-h-\frac e6 .\qquad\blacksquare
```

**Remarks.**

- The mean of the 12 sizes is *exactly* m/2 − h − e/6. So the best of the 12 sets is always at most this large, and it is easy to write down.
- In the language of probability: a random perfect code contains a given corner with probability 1/4, and a given pair of opposite corners of a hexagon with probability 1/6.
- For a benzenoid n − m + h = 1 by Euler's formula, and (3) says $`n_{22}-e=6`$. T. Newton proved this identity too (2026, see [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md)). The theorem does not need Euler's formula.

## 4. Numbers 3 and 5 of the list are false

For benzenoids the source lists five more bounds, on page 833. In our notation they are

| No. | bound for γ | |
|---:|---|---|
| 1 | h + e + 1 | not settled here |
| 2 | $`n_{22}/2`$ + (number of interior edges) − 1 | not settled here |
| 3 | m/2 − e | false |
| 4 | $`n_2/2+2n_{23}`$ | false |
| 5 | max(h, $`n_{23}`$) + 1 | false |

**The example B(s).** Take a zigzag row of s + 2 hexagons, the *spine*. Each of the s inner hexagons of the spine has two neighbours in the spine, and one side which is not next to a side shared with them. Hang one more hexagon on this side. The picture shows B(10).

![The benzenoid B(10): a zigzag spine of 12 hexagons, with one hexagon hung on each of the 10 inner ones. The 12 end hexagons are grey. 26 corners are black, and every other corner has a black neighbour](example.svg)

**Counts.** There are h = 2s + 2 hexagons. The s inner ones are next to three others. The other s + 2, the *end hexagons* (grey), are next to one. There are h − 1 = 2s + 1 shared edges, and no corner lies in three of the hexagons (the pattern repeats after two steps of the spine, so the picture shows this for every s). So m = 6h − (2s + 1) = 10s + 11 and n = m − h + 1 = 8s + 10.

- In an inner hexagon all six corners have degree 3. Its three free sides count for e. So e = 3s.
- An end hexagon has four consecutive corners of degree 2. Two of its free sides have the end degrees 2 and 3. So $`n_{23}=2s+4`$.

**Proposition 2.** γ(B(s)) ≥ (9s + 12)/4.

*Proof.* Let $`x_1,x_2,x_3,x_4`$ be the four consecutive corners of degree 2 in an end hexagon. A corner that dominates $`x_2`$ is $`x_1`$, $`x_2`$ or $`x_3`$. It has degree 2, so it dominates only 3 corners, itself included. So a dominating set has at least s + 2 members that dominate only 3 corners, one for each end hexagon. The others dominate at most 4. So 4γ − (s + 2) ≥ n = 8s + 10. ∎

**s = 10, 22 hexagons.** Here n = 90, m = 111, e = 30 and $`n_{23}=24`$. By Proposition 2, γ ≥ 25.5, so **γ ≥ 26**. (Or directly: 25 chosen corners dominate at most 12 · 3 + 13 · 4 = 88 < 90.)

- No. 3 says γ ≤ 55.5 − 30 = **25.5**.
- No. 5 says γ ≤ max(22, 24) + 1 = **25**.

Both are false. The 26 black corners in the picture form a dominating set, so γ = 26.

**All s ≥ 9.** No. 3 says γ ≤ 2s + 5.5, and no. 5 says γ ≤ 2s + 5. For s = 9 (20 hexagons) these are 23.5 and 23, and Proposition 2 gives γ ≥ 23.25, so γ ≥ 24. For s ≥ 11 we have (9s + 12)/4 > 2s + 5.5. So both bounds are false for all s ≥ 9, and the difference grows without limit.

For s = 8 (18 hexagons) the programs give γ = 22, and the bounds are 21.5 and 21. Here Proposition 2 only gives 21, so this case rests on the computer. We do not know the smallest examples. They have more than 12 hexagons.

## 5. Number 4 of the list is false

A corner dominates at most four corners. So γ ≥ n/4 always. No. 4 says that γ is at most $`n_2/2+2n_{23}`$. This number only depends on the border, so it must fail for large round pieces.

**By hand.** Take one hexagon and k − 1 rings of hexagons around it. Then h = 3k² − 3k + 1 and n = 6k². So m = n + h − 1 = 9k² − 3k, $`n_2=3n-2m=6k`$ and b = 2m − 6h = 12k − 6. For k ≥ 2 no two corners of degree 3 are neighbours on the border, so e = 0, $`n_{22}=6`$ by (3), and $`n_{23}=12k-12`$. No. 4 says γ ≤ 27k − 24. For k = 18 this is 462. But γ ≥ 6 · 18²/4 = **486**. This example has 919 hexagons.

**A smaller one, with 323 hexagons.** Take all hexagons (q, r) with

−12 ≤ q ≤ 11, −11 ≤ r ≤ 12, −12 ≤ q + r ≤ 12, −18 ≤ q − r ≤ 15, −18 ≤ 2q + r ≤ 18, −18 ≤ q + 2r ≤ 18.

This is a piece with twelve sides. The program counts n = 720, $`n_2=76`$ and $`n_{23}=70`$. No. 4 says γ ≤ 38 + 140 = **178**, but γ ≥ 720/4 = **180**. We do not claim that this is the smallest example.

## 6. When is the bound of Theorem 1 exact?

This section is a computer result, not a theorem. Among all benzenoids with at most 12 hexagons, γ = m/2 − h − e/6 holds for exactly one each with h = 1, 4, 7 and 10 (up to turning and reflecting), and for no other.

| h | n | m | e | γ | centres (q, r) of the hexagons |
|---:|---:|---:|---:|---:|---|
| 1 | 6 | 6 | 0 | 2 | (0,0) |
| 4 | 18 | 21 | 3 | 6 | (0,1), (1,1), (1,2), (2,0): one hexagon with three others around it, this is B(1) |
| 7 | 30 | 36 | 6 | 10 | (0,1), (0,4), (1,1), (1,2), (1,3), (2,0), (2,3) |
| 10 | 42 | 51 | 9 | 14 | (0,1), (0,4), (1,1), (1,2), (1,3), (2,0), (2,3), (3,3), (3,4), (4,2) |

In the weaker form γ = m/2 − h equality holds only for one hexagon. In all four cases γ = n/3. We do not know whether there are infinitely many cases of equality.
