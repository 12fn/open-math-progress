# The square uniquely maximizes the Downright and LCTR game trees

## Statement

Eric Gottlieb, Matjaž Krnc and Peter Muršič, [*Sprague-Grundy values and complexity for LCTR*, arXiv:2207.05599v2, p. 23](https://arxiv.org/pdf/2207.05599v2#page=23). The small grid in the paper is transcribed as $\text{▦}$.

> **Conjecture 27.** The number of nodes in the game tree of any game of Downright and LCTR on a partition of size $n^2$ is maximized in the partition $\text{▦}_{n,n}$, i.e. the square partition.

**Theorem.** Let $n$ be a positive integer and $\lambda$ a partition of $n^2$. Write $D(\lambda)$ and $L(\lambda)$ for the respective numbers of nodes, including the root. Then
```math
D(\lambda)\le \binom{2n}{n}-1,\qquad
L(\lambda)\le 2\binom{2n}{n}-1.
```
Equality in either inequality holds exactly for $\lambda=(n^n)$.

## 1. The score of a diagram

Use zero-based row and column indices, and let $w_0\ge\cdots\ge w_{r-1}>0$ be the row widths. Set $w_i=0$ for $i\ge r$. The rules and tree conventions are those of [§§2.4, 3 and 7.2](https://arxiv.org/pdf/2207.05599v2#page=6).

A Downright node is a history of unit steps down or right from the top-left box. For any box $(i,j)$ all orders of the $i$ down and $j$ right steps are legal, since the whole rectangle from $(0,0)$ to $(i,j)$ belongs to the diagram. The empty history gives the root. Thus
```math
D(\lambda)=\sum_{i=0}^{r-1}\sum_{j=0}^{w_i-1}\binom{i+j}{i}
=\sum_{i=0}^{r-1}\binom{i+w_i}{i+1}.
\qquad\text{(1)}
```
The inner sum telescopes by Pascal's identity.

In LCTR, after deleting $i$ top rows and $j$ left columns the remainder is nonempty exactly when $(i,j)$ is a box. Consequently the internal nodes are in bijection with Downright histories. Each internal node has two children, one per move, including when both moves empty the diagram. The latter convention is explicit in [the proof of Lemma 25, p. 22](https://arxiv.org/pdf/2207.05599v2#page=22). Counting edges yields
```math
L(\lambda)-1=2D(\lambda).
\qquad\text{(2)}
```

## 2. A convex combination of rectangles

Extend each summand in (1) to real $x\ge0$ by
```math
f_i(x)=\frac{x(x+1)\cdots(x+i)}{(i+1)!}.
```
This polynomial has nonnegative coefficients, so its second derivative is nonnegative on that half-line. In particular $f_i$ is convex, and $f_i(0)=0$. Define
```math
P_h(x)=\prod_{j=1}^{h}\left(1+\frac{x}{j}\right),\qquad P_0(x)=1.
```
Since $P_{i+1}(x)-P_i(x)=P_i(x)x/(i+1)=f_i(x)$,
```math
1+\sum_{i=0}^{h-1} f_i(x)=P_h(x).
\qquad\text{(3)}
```
This works even at nonintegral widths.

Put $N=n^2$. For $1\le h\le r$, take $x_h=N/h$ and let $v^{(h)}$ have width $x_h$ in its first $h$ rows and zero thereafter. Set
```math
a_h=\frac{h(w_{h-1}-w_h)}{N}.
```
These numbers are nonnegative. Summation gives $\sum_{h=1}^r h(w_{h-1}-w_h)=\sum_{i=0}^{r-1}w_i=N$, so they sum to one. For each $`0\le i<r`$,
```math
\sum_{h=1}^r a_h v^{(h)}_i=\sum_{h=i+1}^r(w_{h-1}-w_h)=w_i.
```
Apply the finite convexity inequality to $f_i$ at this average, then sum over $i$ and use (3). This gives
```math
1+D(\lambda)\le \sum_{h=1}^r a_h P_h(x_h).
\qquad\text{(4)}
```

## 3. Comparing equal-area rectangles

Fix an integer $h\ge1$ and a real $x>0$ with $hx=n^2$. For integers $k\ge0$ write
```math
P_h(x;k)=\prod_{j=1}^h\left(1+\frac{x}{k+j}\right).
```
It starts at $P_h(x)$ and tends to $1$ as $k\to\infty$, since $h$ is fixed. Cancel the common factors in two adjacent products. For $t=k+1$,
```math
\frac{P_h(x;k)}{P_h(x;k+1)}
=\frac{(t+x)(t+h)}{t(t+h+x)}
=1+\frac{n^2}{t(t+h+x)}.
\qquad\text{(5)}
```
If $h\ne n$ then $h+x-2n=(h-n)^2/h>0$. Thus the ratio (5) is strictly smaller than the corresponding ratio with $h=x=n$. It follows, by positivity, that
```math
Q_k=\frac{P_h(x;k)}{P_n(n;k)}
\quad\text{satisfies}\quad Q_k<Q_{k+1}.
```
But $Q_k\to1$, so $`Q_0<Q_1\le1`$. For $h=n$ we have $x=n$. We have proved
```math
P_h(x)\le P_n(n)=\binom{2n}{n},
\qquad\text{with equality exactly when } h=n.
\qquad\text{(6)}
```

## 4. Attainment and uniqueness

Equations (4) and (6) give the Downright bound. The square attains it by (1) and (3). If any $a_h>0$ has $h\ne n$, the weighted average in (4) is strictly below the bound. Hence equality requires all the weight at $h=n$, and then the width vector itself equals $v^{(n)}$. Equation (2) transfers both the bound and its equality case to LCTR. $\square$

For area zero there is only the empty partition. LCTR has one terminal node. Downright requires an initial box, so the formalization uses the empty tree of size zero as the extension there. Both formulas hold with that convention.

The convex decomposition and the product comparison were suggested in the supplied scout note (unpublished scout note). The shifted finite products above make the strict case explicit. The [Lean proof](lean/Conjecture27.lean) independently derives (1) and (2) by first-move recursion.
