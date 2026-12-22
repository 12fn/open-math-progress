# How many assignments survive short pitches?

> **Checking status** — written by an AI referee and checked by two more AI sessions. No human review or Lean formalization.

Use the mirror array of [§§2–5](proof.md), with $`m`$ rows, $`n`$ columns, unit pleat width and $`k=\cot\theta\ge1`$. Each pitch $`d`$ exceeds $`k+1`$ and each outer margin exceeds $`(k+1)/2`$. Call a pitch **short** if $`d<k+2`$. At 45° this means $`2<d<3`$.

**Bound.** Count a rectangle once if two pleats have their longer parallel edges on it and the pitch across the rectangle between those pleats is short. Include rectangles at the boundary. If the count is $`R`$, at most

```math
2^{2mn+m+n-R}
```

assignments fold. In particular, if every pitch is short, $`R=mn-1`$. The fraction that folds is at most $`2^{1-mn}`$, and the number is at most $`2^{mn+m+n+1}`$.

## Why each rectangle costs one independent choice

Take a counted rectangle between two columns. By reflection we may place it above two neighboring twists. As in §5 put $`L=d-k-1`$, so $`0<L<1`$. Just beyond the two bevels the rectangle occupies the transverse interval $`(0,L)`$. Its two pleats cover $`(0,1)`$ and $`(L-1,L)`$. This slice has positive room along the pleats. At an interior link the next longitudinal gap is positive. At a boundary the surplus of the margin over $`(k+1)/2`$ is positive.

Each pleat therefore passes through the other's crease with the rectangle. If both lie above the rectangle, whichever lies lower separates the other from the rectangle at that other's crease. Their order cannot change across the shared strip. Reversal excludes both below as well. A quarter turn proves the same assertion between rows. Hence these pleats must have **opposite signs**.

Each trapezoid has just one longer parallel edge. It can belong to only one of these pairs. At each corner of a rectangle, one incident pleat presents its longer edge and the other its shorter edge. Hence two longer edges must be opposite and there cannot be a third. The pairs are disjoint even when a rectangle can be found from either of two neighboring rows. The signs are independent bits by §2. Each pair leaves two choices out of four, proving the bound.

## Counting without duplication

Number columns and rows from zero, starting at the lower left with the reference twist of §2. Its north pleat has the longer edge on the right, and its west pleat has the longer edge above. Each step to an adjacent twist reverses the hand.

* Between columns $`x,x+1`$, let $`r`$ be the number of rows below a rectangle, from 0 to $`m`$. Its vertical edges are the longer ones of their pleats exactly when $`x+r`$ is odd.
* Between rows $`y,y+1`$, let $`c`$ be the number of columns to the left, from 0 to $`n`$. Its horizontal edges qualify exactly when $`y+c`$ is even.

These tests give $`R`$ for arbitrary short pitches by keeping only the relevant gaps. With all horizontal pitches short and no vertical ones short the count is the first summand below. If both directions are short it is

```math
R=\left\lfloor\frac{(m+1)(n-1)}2\right\rfloor+
  \left\lceil\frac{(m-1)(n+1)}2\right\rceil=mn-1.
```

The two products have the same parity and sum to $`2mn-2`$. Starting with the mirror twist exchanges floor and ceiling.

## Where the bound loses information

Here $`k=1`$, all four margins are 2 and the lower-left twist is the reference one. All pitches are $`5/2`$ except in the second row of the table, where the horizontal pitches from left to right are $`9/4`$ and $`5/2`$.

| Rows × columns | Local assignments | Upper bound | Foldable assignments |
|---|---:|---:|---:|
| 1 × 2 | 128 | 64 | 32 |
| 1 × 3 | 1,024 | 256 | 72 |
| 2 × 2 | 4,096 | 512 | 64 |
| 3 × 3 | 16,777,216 | 65,536 | 1,632 |

One might try imposing both rules of [Proposition 5](proof.md) at every short link, rotating or reflecting to put the paired pleats above it. On the three-twist strip 80 assignments pass both tests but only 72 fold. On the 2 × 2 sheet 48 of the 64 foldable assignments fail the second test. The two-twist proof of that test uses room on both sides of the link.

The bound is proved above. The table gives finite computations. [pairs.py](checks/pairs.py) checks the parity counts, disjointness and crossing constraints. [counts.py](checks/counts.py) counts sign choices using the main proof's exact meshes and a separate search. Neither uses the referee's programs. The general growth rate remains open here.
