# When a new arc raises a rank: convexity is necessary

This page proves Theorem 1 of the [README](README.md). The source is [Boldi, Furia and Prezioso, §§2, 6.3 and 9](https://arxiv.org/pdf/2506.19670#page=16).

## Theorem

Let $`a_0,a_1,a_2,\ldots`$ be real numbers, the *weights*. For a vertex $`v`$ of a finite directed graph $`G`$ put

```math
C_G(v)=\sum_{z\in V} a_{d_G(z,v)},\qquad a_\infty=0,
```

where $`d_G(z,v)`$ is the length of a shortest directed path from $`z`$ to $`v`$, and $`\infty`$ if there is none. Write

```math
b_i=a_i-a_{i+1},\qquad D_i=b_i-b_{i+1}=a_i-2a_{i+1}+a_{i+2}\qquad(i\ge1).
```

The value $`a_0`$ is arbitrary, since it adds the same constant to every score.

Insert a missing arc $`x\to y`$ with $`x\ne y`$, and call the new graph $`G'`$. The weights are *rank monotone* if for every such insertion and every $`w\ne y`$, $`C_G(w)\le C_G(y)`$ implies $`C_{G'}(w)<C_{G'}(y)`$. In words, whoever was tied with $`y`$ or below $`y`$ is strictly below $`y`$ afterwards. This is Definition 11 of the paper. Its footnote says that earlier work calls the property *strict* rank monotonicity.

On all finite digraphs the weights are rank monotone **if and only if**

```math
a_i\ge0,\qquad b_i\ge0,\qquad D_i\ge0\quad(i\ge1),
\qquad D_1>0.                                             \tag{1}
```

Here $`b_1>0`$ follows from $`D_1>0`$ and $`b_2\ge0`$. On the strongly connected digraphs alone, the same equivalence holds with the condition $`a_i\ge0`$ dropped.

**Loops.** The paper allows loops, and Definition 11 only says that the arc is absent. We require $`x\ne y`$, as the proof of Proposition 4 does, where the old distance from $`x`$ to $`y`$ is more than one. If adding a loop also counted as a test, no weights would pass: two mutually adjacent vertices are tied, and stay tied after a loop is added, since a loop changes no distance.

## 1. Why convexity is necessary

The idea is to build a graph in which $`y`$ and a rival $`w`$ are tied by symmetry. Then the gains from the new arc alone decide who ends up ahead. Adding many leaves at one distance makes a single $`D_i`$ dominate the difference. That kind of amplification has a precedent, for undirected graphs and a property of gains called basin dominance, in [Boldi, D'Ascenzo, Furia and Vigna, Theorem 5.4 and Fig. 3](https://doi.org/10.1007/s13278-024-01285-y). A comparison of gains alone does not settle a question about ranks. The tie does.

**The graph.** Join $`y`$ and $`w`$, the two *hubs*, by arcs in both directions. Add the path $`x\to z\to y`$ and a mirror image $`\bar x\to\bar z\to w`$. Further vertices may be attached above $`x`$ as a tree whose arcs point towards $`x`$. Such a vertex has *depth* $`r`$ if it reaches $`x`$ in $`r`$ steps, and $`x`$ itself has depth 0. Attach the same tree above $`\bar x`$. Then insert $`x\to y`$. The following ordered pairs are distances **to** $`(y,w)`$.

| source | before | after |
|---|---|---|
| $`y`$ | (0,1) | (0,1) |
| $`w`$ | (1,0) | (1,0) |
| $`z`$ | (1,2) | (1,2) |
| $`\bar z`$ | (2,1) | (2,1) |
| depth $`r`$ on the $`x`$ side | $`(r+2,r+3)`$ | $`(r+1,r+2)`$ |
| depth $`r`$ on the $`\bar x`$ side | $`(r+3,r+2)`$ | $`(r+3,r+2)`$ |

Before insertion all routes between branches pass through the hubs and each vertex of a branch has only one arc out, one step nearer to its hub. After insertion the new arc saves one step for exactly the sources in the last row but one. This proves the table. It stays valid if all original edges are made bidirectional, which gives strongly connected examples. Indeed the graph is then an undirected tree, with unique simple paths. For a source outside the subtree of $`x`$, reaching $`x`$ to use the new arc requires passing $`z`$, which is already one step from $`y`$. For a source in that subtree the route to $`x`$ is compulsory, and the other hub still requires the hub edge.

**The gap.** The scores of $`y`$ and $`w`$ agree before the insertion by symmetry. With $`j=r+1`$ each affected source increases $`C(y)-C(w)`$ by $`D_j`$. With no further vertices attached, only $`x`$ is affected, and this forces $`D_1>0`$. For $`i\ge2`$ take one vertex at each depth $`0,\ldots,i-2`$ on a chain and $`N`$ leaves pointing to the last one, separately on each side. The new difference $`C_{G'}(y)-C_{G'}(w)`$ must satisfy

```math
\sum_{j=1}^{i-1}D_j+ND_i>0.
```

Since $`N`$ can be arbitrarily large, $`D_i\ge0`$. The Lean proof establishes this implication on all finite digraphs with the directed branches directly from walks.

## 2. The other necessary conditions

These conditions are already in the paper (Lemma 1 and Proposition 3). Here are direct tests, which also cover the strongly connected case.

**Differences.** Use the two-way tree above but also add both directions of $`xw`$ and $`\bar x y`$ **before** the insertion. Reflection still ties the hubs. For a source at depth $`r`$ above $`x`$, distances now change from $`(r+2,r+1)`$ to $`(r+1,r+1)`$. No other source improves either distance. Indeed routes newly using $`x\to y`$ from outside the subtree must reach $`x`$ through $`z`$ or $`w`$, both adjacent to $`y`$. Each source in the tree above $`x`$ thus adds $`b_{r+1}`$ to $`C(y)-C(w)`$. As in section 1, first without and then with $`N`$ leaves, this forces $`b_1>0`$ and $`b_i\ge0`$ for every $`i\ge2`$.

**Signs.** For all digraphs take two vertices $`y,w`$ without arcs and a separate inward chain ending at $`x`$. Insert $`x\to y`$. Each source at depth $`r`$ above $`x`$ now contributes $`a_{r+1}`$ to the gap, previously zero. Using $`x`$ alone forces $`a_1>0`$, and using the same chain with $`N`$ leaves forces $`a_i\ge0`$ for $`i\ge2`$. No other assumption on the weights was used.

## 3. Why the conditions are sufficient

This is the argument of Proposition 4 of the paper, with infinite distances written out. Fix $`w\ne y`$. For any source $`v`$, if its distance to $`w`$ does not improve, its gain at $`w`$ is zero and its gain at $`y`$ is nonnegative. This uses monotonicity at positive distances and, when needed, $`a_i\ge a_\infty`$. Self-distances never change. For $`v=x`$ the gain at $`y`$ is strictly positive since $`b_1>0`$ and, in the unreachable case, $`a_1>0`$.

If distance to $`w`$ improves, a shortest new path uses the inserted arc once. Its prefix through $`y`$ is shortest and its suffix has the old shortest length $`q=d_G(y,w)\ge1`$, since a shorter path from $`y`$ could replace it. Thus the new distances to $`y,w`$ are $`i,i+q`$, $`i\ge1`$. The old distances $`j,h`$ satisfy $`j>i`$, $`i+q<h\le j+q`$ by the old triangle inequality, with infinity allowed. If $`j`$ is finite,

```math
a_{i+q}-a_h\le a_{i+q}-a_{j+q}
=\sum_{r=i}^{j-1}b_{r+q}\le\sum_{r=i}^{j-1}b_r=a_i-a_j.
```

For $`v=x`$, $`i=1`$ and the comparison of the first terms, $`b_{1+q}<b_1`$, is strict. If $`j=\infty`$, then $`a_{i+q}-a_h\le a_{i+q}\le a_i`$, again strictly for $`i=1`$. In strongly connected graphs only the finite cases occur. Summing proves that $`y`$ gains strictly more than $`w`$, even when $`w=x`$. Since $`w`$ was not above $`y`$ before, it is strictly below $`y`$ afterwards. This proves the theorem and the strongly connected variant.
