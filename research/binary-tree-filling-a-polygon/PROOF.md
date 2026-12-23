# Proofs: the binary tree with branches of equal length

## 1. Setting

The plane is the plane of complex numbers. The trunk goes from 0 to 1. A branch with the direction $`e^{i\theta s}`$ is followed by two branches with the directions $`e^{i\theta(s+1)}`$ and $`e^{i\theta(s-1)}`$. All have length 1. So the set $`C_n`$ of the end points after n branchings consists of the numbers

```math
1+\sum_{k=1}^n e^{i\theta s_k},\qquad s_0=0,\quad s_k=s_{k-1}\pm1 .\qquad(1)
```

We call $`(s_0,\dots,s_n)`$ a walk. For every integer j let

```math
m_j=\tfrac12\bigl(e^{i\theta j}+e^{i\theta(j+1)}\bigr)=\cos\frac\theta2\;e^{i\theta(j+1/2)} .\qquad(2)
```

A step from j to j + 1 and back, or from j + 1 to j and back, contributes $`2m_j`$ to the sum in (1).

## 2. Rational angles

Let θ = 2πp/q in lowest terms with q ≥ 3. The numbers $`e^{i\theta j}`$, j = 0, …, q − 1, are the q-th roots of 1. And cos(θ/2) = cos(πp/q) is not 0, because p/q ≠ 1/2 modulo 1. So $`m_0,\dots,m_{q-1}`$ are the corners of a regular q-gon with the centre 0. Let P be this polygon with its interior. It is convex and contains 0, so LP ⊆ nP for 0 ≤ L ≤ n. All its points have modulus at most 1.

**Theorem 1.** Every point of $`C_n`$ is at most q away from nP. Every point of nP is at most 2q + 11 away from $`C_n`$.

*Proof, first part.* Take a walk and look at $`s_k`$ modulo q. This is a walk on a cycle with q places. If some place is visited twice, there is a closed part $`s_i,\dots,s_l`$ with $`s_i\equiv s_l`$ and no other repetition. Remove the steps i + 1, …, l. The rest is again a walk on the cycle. Repeat this until no place is visited twice. Then at most q − 1 steps are left.

A removed part without another repetition is one of two things. It is a step to a neighbour and back. Then it has 2 steps, and its sum is $`2m_j`$ for some j. Or it is a full turn. Then it has q steps, and its sum is the sum of all q-th roots of 1, which is 0. In both cases a part with ℓ steps has its sum in ℓP. As P is convex, all removed parts together, with L ≤ n steps, have their sum in LP ⊆ nP. There remain at most q − 1 numbers of modulus 1, and the number 1 for the trunk. So the end point is at most q away from nP.

*Second part, n < q.* A point of nP has modulus at most n, and an end point has modulus at most n + 1. So their distance is at most 2n + 1 < 2q.

*Second part, n ≥ q.* Let z ∈ P. By Carathéodory's theorem z is a weighted mean of at most three corners,

```math
z=\sum_j w_jm_j,\qquad w_j\ge0,\quad \sum_jw_j=1,
```

with at most three $`w_j\ne0`$, 0 ≤ j ≤ q − 1. Put $`a_j=2\lfloor(n-q)w_j/2\rfloor`$, an even number. Walk from 0 to 1, 2, …, q − 1. At the place j, before going on, insert $`a_j`$ steps j → j + 1 → j → …, which end at j. This takes

```math
T=q-1+\sum_ja_j\le q-1+(n-q)=n-1
```

steps. Each of at most three rounding errors is smaller than 2. So T > q − 1 + (n − q) − 6 = n − 7, and at most 6 steps are left. Choose them freely.

Let O = $`n-\sum a_j`$ be the number of steps that are not inserted. We have O ≤ (q − 1) + 6 = q + 5. The inserted steps contribute $`\sum a_jm_j`$. The difference of the end point and nz consists of

- the trunk: modulus 1,
- the other steps: modulus at most O,
- $`\sum(a_j-nw_j)m_j`$: here $`a_j\le nw_j`$ and $`|m_j|\le1`$, so the modulus is at most $`\sum(nw_j-a_j)=n-\sum a_j=O`$.

Together this is at most 1 + 2O ≤ 2q + 11. ∎

**Corollary.** The Hausdorff distance between $`C_n/n`$ and P is at most (2q + 11)/n.

With the factor 1/(n + 1) of the source the limit is the same, because $`C_n/n`$ and $`C_n/(n+1)`$ differ by at most 1/n at each point.

**The order 1/n.** Let q be 3, 4 or 6. Then all numbers in (1) lie in the grid of the numbers $`x+ye^{2\pi i/q}`$ with integers x, y. The plane contains points whose distance from this grid is at least 1/2, and they repeat with the grid. So nP contains such a point for all large n, and the Hausdorff distance between $`C_n/n`$ and P is at least 1/(2n).

**The position.** Replacing p by q − p exchanges left and right and gives the same tree. So let 0 < p < q/2. Then cos(θ/2) > 0, and by (2) the corners have the directions πp/q + (multiples of 2π/q).

- p even (so q is odd): πp/q is a multiple of 2π/q. So one corner has the direction 0, the direction of the trunk.
- p odd: the directions of the corners are the odd multiples of π/q. The direction 0 is halfway between two of them. So a side faces it. If q is odd as well, then π = q · π/q is one of the directions, and a corner points backwards.

**q = 1 and q = 2.** For θ = 0 all terms in (1) are 1, and $`C_n=\{n+1\}`$. For θ = 180° we have $`e^{i\theta s_k}=(-1)^k`$, because $`s_k`$ and k are both even or both odd. So $`C_n=\{1\}`$ for even n and {0} for odd n.

## 3. Irrational angles

**Theorem 2.** Let θ/360° be irrational and ρ = |cos(θ/2)|. Then $`C_n/n`$ converges in the Hausdorff distance to the disc with centre 0 and radius ρ.

*Proof.* Two steps in a row contribute $`e^{i\theta s}+e^{i\theta(s\pm1)}`$, which has modulus 2ρ. So all points of $`C_n`$ have modulus at most nρ + 2.

For the other direction let ε > 0. The points $`m_0,m_1,m_2,\dots`$ are dense in the circle of radius ρ. So there is a J such that every point of this circle is within ε of one of $`m_0,\dots,m_J`$. The convex hull of these points contains the disc of radius ρ − ε (if ρ > ε), because it reaches at least ρ − ε in every direction. Now the construction in the second part of the proof above, with J + 1 in place of q, shows that every point z of the convex hull has a point of $`C_n/n`$ within c/n, where c depends only on J. Every point of the disc of radius ρ is within ε of the disc of radius ρ − ε. So for large n it is within 2ε of $`C_n/n`$. ∎

## 4. How many branches end where

**Theorem 3.** Let cos θ ≠ ±1. The mean of |z − 1|² over the end points z of all $`2^n`$ branches is

```math
\sum_{k=1}^n\sum_{l=1}^n(\cos\theta)^{|k-l|}\ \le\ n\,\frac{1+|\cos\theta|}{1-|\cos\theta|}.
```

*Proof.* Choose every sign in (1) at random, independently, each with probability 1/2. For k > l the number $`s_k-s_l`$ is a sum of k − l independent signs. So the mean of $`e^{i\theta(s_k-s_l)}`$ is $`\bigl(\tfrac12e^{i\theta}+\tfrac12e^{-i\theta}\bigr)^{k-l}=(\cos\theta)^{k-l}`$. For k < l the result is the same with l − k. Expand $`\bigl|\sum e^{i\theta s_k}\bigr|^2`$ as a double sum over k and l. This gives the formula. For the bound compare each inner sum with two geometric series. ∎

So for any c > 0 the fraction of the branches whose end point is more than cn away from 1 is at most a constant divided by c²n. This tends to 0.
