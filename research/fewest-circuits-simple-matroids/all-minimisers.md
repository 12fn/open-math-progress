# All optimal configurations for odd rank and at least 2n points

> **Status (23 December 2026): AI-generated, no human review.** Written by an AI referee and checked by two more AI sessions, one of them on our other machine. Each read the proof line by line and wrote its own program. Not formalised in Lean.

[Back to the overview](README.md) · [proof of the main results](proof.md)

This page uses the notation of [proof.md](proof.md). There, Theorem 4 says when the best configuration is unique. Here is the complete list for every $`m\ge2n`$ when $`n`$ is odd. (For even $`n`$ and $`m\ge2n`$ it is always unique, by Theorem 4.)

We need a few more planes with 7 points. All of them, and $`P_7`$, have 17 circuits and are sets of real vectors.

* $`A`$: two 4-point lines sharing a point.
* $`B`$: one 4-point line and three 3-point lines. Take a triangle and a line cutting its three sides, with a fourth point on that line.
* $`F_7^-`$: seven points with exactly six 3-point lines (the non-Fano plane).

## Theorem E

Let $`n`$ be odd and $`m\ge2n`$. Put $`t=(n-1)/2`$. Configurations are counted up to isomorphism of matroids.

**1. Among all simple matroids** the minimiser is unique for every $`m\ge2n`$.

| sizes | the only minimiser |
|---|---|
| $`2n\le m\le(5n-3)/2`$ | $`K_4`$ plus $`t-1`$ lines of 4 or 5 points |
| $`(5n-1)/2\le m\le3n-2`$ | $`F_7`$ plus $`t-1`$ lines of 5 or 6 points |
| $`3n-1\le m\le(7n-7)/2`$ | $`F_7`$ plus $`t-1`$ lines of 6 or 7 points |
| $`m\ge(7n-5)/2`$ | the configuration of 1998 |

**2. Among real vectors**, and among matroids without $`F_7`$-minor, let $`(5n-1)/2\le m\le3n-2`$. The minimisers are exactly these:

* $`Q`$ plus $`t-1`$ lines of 5 or 6 points, with $`Q`$ one of $`P_7,A,B,F_7^-`$;
* for $`m\le3n-3`$ also $`K_4`$ plus $`t-1`$ lines of 5 or 6 points.

So there are 5 minimisers for $`m\le3n-3`$ and 4 for $`m=3n-2`$. For $`n=3`$ the only size in the range is $`m=7`$, with 4 of them.

**A remark on seven vectors in rank 3.** The 1998 paper draws three optimal sets of 7 vectors: $`P_7`$, $`A`$ and $`F_7^-`$. We found no picture of $`B`$ there. The [2013 survey](https://doi.org/10.18514/MMN.2013.479) says that P. Sellers pointed out a missing configuration in the list for 3, 4 and 7 vectors, without saying which one it was.

## Proof

**Lines.** $`S_q(L_k)=0`$ for $`k=q,q+1`$. The next smallest values are $`S_5(L_4)=4`$, $`S_5(L_7)=5`$, and $`S_6(L_5)=5`$, $`S_6(L_8)=6`$.

**The Fano plane.** $`\delta(F_7)=8`$. If the new point $`y`$ is parallel to a point of $`F_7`$, there are $`1+3+4=8`$ circuits through it. If not, $`y`$ lies on at most one line of $`F_7`$, because two lines of $`F_7`$ meet in a point and $`y`$ would be parallel to it. Then there are 28 circuits, or $`3+(28-12)=19`$.

Let $`(q,\sigma)=(5,3)`$ or $`(6,2)`$.

**(E1)** *If $`r(N)`$ is even and $`S_q(N)\le\sigma`$, then $`N`$ is a sum of lines of $`q`$ or $`q+1`$ points.*

Rank 0 and rank 2 are clear. In higher rank use Proposition 11. Case (I) gives $`S_q(N)\ge S_q(P)\ge T'_q>\sigma`$ and case (II) gives $`S_q(N)>T_q>\sigma`$. So case (III) holds, with $`S_q(L)\le\sigma`$ and $`S_q(N/L)\le\sigma`$. Then $`L`$ has $`q`$ or $`q+1`$ points, and $`N/L`$ is a sum of such lines by induction. A circuit of $`N/L`$ that is independent in $`N`$ would raise the bound of Lemma 6 by at least $`\delta(L)-1=\binom{k-1}2\ge6>\sigma`$, where $`k=|L|`$. So there is none, and $`N=L\oplus N/L`$ as in Lemma 12.

**(E2)** *If $`r(M)`$ is odd and $`S_5(M)\le7`$ or $`S_6(M)\le16`$, then $`M=Q\oplus`$ lines of $`q`$ or $`q+1`$ points (with $`q=5`$ or $`q=6`$). Here $`Q`$ is one of $`F_7,P_7,A,B,F_7^-,K_4`$ for $`q=5`$, and one of $`F_7,P_8`$ for $`q=6`$.*

*Planes, $`q=5`$.* With $`h`$ from Corollary 10, $`h(4)`$ and $`h(5)`$ are at least 13, $`h(6)=8`$, $`h(7)=7`$, and $`h(v)\ge11`$ for $`v\ge8`$. A plane with three points has $`S_5=30`$. So $`S_5(P)\le7`$ means that $`P`$ is $`K_4`$ (with $`S_5=7`$), $`F_7`$ (with $`S_5=4`$) or a 7-point plane with 17 circuits. Let $`P`$ be of the last kind.

* If the longest line has 3 points, there are six such lines, and 3 of the 21 pairs are not covered by them. Every point is in an even number of uncovered pairs, so these three pairs form a triangle. Adding the triangle as a line gives a Steiner triple system on 7 points. So $`P=F_7^-`$.
* If the longest line $`L`$ has $`k\ge4`$ points and $`b`$ points are off $`L`$, equality in Proposition 9 needs $`b=2`$, which is $`P_7`$, or $`k=4`$ and $`b=3`$, with each of the three pairs off $`L`$ on a line that meets $`L`$ in a point. The latter is $`A`$ if the three points off $`L`$ are collinear, and $`B`$ if not.

*Planes, $`q=6`$.* $`S_6(P)\le16`$ means $`F_7`$ (with $`S_6=14`$) or $`P_8`$ (with $`S_6=16`$), by Corollary 10.

*Induction on $`r(M)`$.* In rank 1, $`S_5=10`$ and $`S_6=20`$, which is too large. Case (II) of Proposition 11 is impossible.

*Case (I).* $`P`$ is one of the planes above. By Lemma 8, $`\delta(P)`$ is at least 5 for $`K_4`$, at least 7 for $`A`$, $`B`$ and $`F_7^-`$, at least 8 for $`P_7`$, and at least 12 for $`P_8`$. For $`F_7`$ it is 8. What is left above $`S_q(P)`$ is at most 3 for $`F_7`$ and $`q=5`$, at most 2 for $`F_7`$ and $`q=6`$, and 0 for the others. A class with $`b_j\ge2`$ adds at least $`(\delta(P)-q+1)E_j`$ in Lemma 6. That is at least 4, 3 and 1 in these cases, which is too much. So $`M/P`$ is simple with $`S_q(M/P)\le\sigma`$, and by (E1) it is a sum of lines. A circuit of $`M/P`$ that is independent in $`M`$ adds at least $`\delta(P)-1\ge4>\sigma`$, which is impossible. So $`M=P\oplus M/P`$.

*Case (III).* $`S_q(M/L)\ge T'_q`$ by Theorem 2, so $`S_q(L)\le T_q-T'_q\le\sigma`$, hence $`S_q(L)=0`$. Again a circuit of $`M/L`$ that is independent in $`M`$ adds at least 6, which is too much. So $`M=L\oplus M/L`$, and induction applies to $`M/L`$. ∎

**Theorem E follows.** The first and last rows of the table are in Theorem 4, except for the size $`m=(7n-5)/2=7t+1`$.

*Let $`q=5`$ and $`m=5t+2+j`$ with $`0\le j<t`$.* Among all simple matroids the least value of $`S_5`$ is 4, and only $`Q=F_7`$ gives it. Without $`F_7`$-minors the least value is 7, and $`Q`$ is one of the other five planes. For $`K_4`$ the lines must hold $`m-6=5(t-1)+j+1`$ points. That is possible only for $`j+1\le t-1`$, which is $`m\le6t=3n-3`$.

*Let $`q=6`$ and $`m=6t+2+j`$ with $`0\le j<t`$.* For $`j\le t-2`$ the least value of $`S_6`$ is 14, and only $`Q=F_7`$ gives it. For $`j=t-1`$ we have $`m=7t+1`$. Then $`F_7`$ with $`t-1`$ lines of at most 7 points has at most $`7t`$ points, so the only $`M`$ with $`S_6(M)\le16`$ is $`P_8`$ plus lines of 7 points. This is the configuration of 1998. In both cases the number of lines of each size is determined by $`m`$. Different planes $`Q`$ give non-isomorphic matroids, because each of these planes and each line with at least 3 points is connected, and the decomposition of a matroid into connected components is unique. ∎

## What the programs add

They support the proof and are not used in it.

* `checks/all_minimisers.py`, written by the checking session, lists all planes with at most 8 points and finds the same planes with small $`S_5`$ and $`S_6`$. It computes $`\delta`$ exactly: 8, 9, 5, 7, 9, 8, 12 for $`F_7,F_7^-,K_4,A,B,P_7,P_8`$, which is at least what the proof uses. It then searches all simple matroids of rank 3, 4 and 5 with at most 12, 13 and 14 points for those that are at least as good as the configuration of 1998. The minimisers are those of Theorem E in every case.
* The referee's own search, `audit-opus/programs/enum2.cpp`, gives the same lists for $`n=3`$, for $`n=5`$ with $`m=10,\ldots,19`$, and for $`n=7`$ with $`m=14,\ldots,20`$. For example $`(5,12)`$, $`(7,17)`$ and $`(7,18)`$ have five minimisers without $`F_7`$, and $`(5,13)`$ and $`(7,19)`$ have four.
* The two programs share no code. They use the same idea for leaving out hopeless cases: some point of a matroid without coloops lies on at least the share $`3/m`$ of all circuits.
