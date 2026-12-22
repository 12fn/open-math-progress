# A smallest counterexample to the forcing independence conjecture

Craig Larson and Nico Van Cleemput, [*Forcing Independence*](https://hrcak.srce.hr/file/166555#page=7), *Croatica Chemica Acta* **86** (2013), 469–475, [doi:10.5562/cca2295](https://doi.org/10.5562/cca2295), ask in Conjecture 7.1 on p. 475 whether empty anti-core and equality of the forcing and independence numbers imply well-coveredness.

This is false. We give a connected counterexample on ten vertices, then determine exactly which pairs of order and independence number occur. The argument is independent of computer searches.

All graphs here are finite, undirected and simple. Write $`k=\alpha(G)`$ for the largest cardinality of an independent set. Call a set of that size a *maximum set* when it is independent. A set $`F`$ forces $`I`$ if $`I`$ is the unique maximum set containing $`F`$. By §3, $`f(G)`$ is the minimum of $`|F|`$ over such pairs $`(F,I)`$. The anti-core consists of the vertices in no maximum set (§4). A graph is well-covered if every inclusion-maximal independent set is maximum (§7(2)).

## 1. The example

Take six cliques in a row. Add every edge between each consecutive pair of cliques and no other edges.

| Position | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| Vertices | 0, 1 | 2 | 3, 4 | 5, 6 | 7 | 8, 9 |

All consecutive vertex labels are adjacent, so the graph is connected. The unions of positions 1–2, 3–4 and 5–6 are three cliques partitioning the vertices. Thus $`k\le3`$. Positions $`1,3,5`$ and positions $`2,4,6`$ each allow independent triples with arbitrary representatives. Hence $`k=3`$ and every vertex belongs to a maximum set.

In any maximum set we can change **any one** of its vertices while keeping the other two. For a vertex in a two-vertex clique, choose its mate. For vertex 2 move to vertex 0, and for vertex 7 move to vertex 9. In each move the replacement is adjacent to the old vertex and has no neighbors outside the old vertex's closed neighborhood. Therefore no proper subset of a maximum set forces it. Each maximum set forces itself, so $`f(G)=3`$.

Yet $`\{2,7\}`$ is independent and maximal. The closed neighborhood of 2 covers positions 1–3 and that of 7 covers positions 4–6. This proves the refutation.

For the certificate counts, the choices of three pairwise nonconsecutive positions have patterns $`135,136,146,246`$, allowing $`4+8+8+4=24`$ maximum sets. A maximal pair of positions must cover the path with its two closed neighborhoods. Each covers at most three positions, so these must be the disjoint three-position intervals centered at 2 and 5. This gives precisely the pair of **vertex labels** 2 and 7. No singleton is maximal. There are four internal edges and $`2+2+4+2+2=12`$ between consecutive cliques. The degrees by position are $`2,4,4,4,4,2`$.

## 2. The sharp bounds

**Theorem.** A counterexample of order $`n`$ and independence number $`k`$ exists if and only if
```math
k\ge3 \qquad\text{and}\qquad n\ge 2k+4.
```
Every counterexample has maximum degree at least four. Thus the implication holds for all graphs of maximum degree at most three, and both minimum order and minimum maximum degree are attained by the same connected example.

**Exchange observation.** Equality $`f(G)=k`$ is equivalent to the following property. For each maximum set $`I`$ and each $`a\in I`$, some $`b_a\notin I`$ makes
```math
(I\setminus\{a\})\cup\{b_a\}
```
a maximum set. Indeed $`I\setminus\{a\}`$ cannot force $`I`$ under equality, and a second maximum set containing it has just this form. Conversely, for any proper subset of $`I`$ one can change a vertex omitted by the subset. This also handles $`k=0`$ since there are then no proper subsets of a maximum set.

This is the exchange form of the paper's Proposition 5.3. Compare also [Pushpalatha et al., Result 2.20, pp. 5–6](https://www.ijcaonline.org/volume21/number2/pxc3873355.pdf#page=5) for a single maximum set. We need the property at every maximum set.

Each $`b_a`$ must be adjacent to $`a`$, since otherwise $`I\cup\{b_a\}`$ would be independent. It is nonadjacent to all of $`I\setminus\{a\}`$. Thus choices for distinct $`a`$'s are distinct. The argument never requires the replacements to be made simultaneously.

**An obstruction.** Suppose $`G`$ is a counterexample. There is an independent set contained in no maximum set, since a smaller maximal independent set has this property. Choose an inclusion-minimal such set $`S`$, and put $`t=|S|`$. The empty set lies in a maximum set and each singleton does too by the anti-core hypothesis. Also an independent set of size $`k`$ is itself maximum. Consequently
```math
2\le t<k .
```
For every $`x\in S`$, the set $`S\setminus\{x\}`$ lies in some maximum set.

For $`x\in S`$ define its private neighbors relative to $`S`$ by
```math
P_x=\{b:N(b)\cap S=\{x\}\}.
```
These sets are pairwise disjoint and avoid $`S`$ by independence.

**Claim.** Each $`|P_x|\ge4`$.

Among maximum sets containing $`S\setminus\{x\}`$, pick $`I`$ minimizing $`|I\cap N(x)|`$. Necessarily $`x\notin I`$. Put $`D=I\cap N(x)`$. If $`D`$ is empty one could add $`x`$. If $`D=\{a\}`$, replacing $`a`$ by $`x`$ gives a maximum set containing $`S`$, since $`a\notin S`$. Both are impossible, so $`|D|\ge2`$. All vertices of $`D`$ belong to $`P_x`$.

For each $`a\in D`$ make a single exchange as above. The resulting maximum set still contains $`S\setminus\{x\}`$. Its new vertex $`b_a`$ must be adjacent to $`x`$, for otherwise $`|I\cap N(x)|`$ would have decreased. It is nonadjacent to $`S\setminus\{x\}`$, hence also belongs to $`P_x`$. These $`|D|`$ distinct new vertices are outside $`I`$. This proves $`|P_x|\ge2|D|\ge4`$, in particular the degree bound.

**Counting.** Fix $`y\in S`$, put $`T=S\setminus\{y\}`$, and let $`J`$ be any maximum set containing $`T`$. Count the following groups of vertices.

| Group | Size |
|---|---:|
| $`J`$ | $`k`$ |
| One replacement for each vertex of $`J\setminus T`$ | $`k-t+1`$ |
| $`y`$ | $`1`$ |
| $`\bigcup_{x\in T}P_x`$ | at least $`4(t-1)`$ |

The first two groups are disjoint by exchange. Every vertex counted there occurs in a maximum set containing $`T`$. Such a set cannot contain $`y`$, since that would include $`S`$, or any private neighbor of a vertex of $`T`$, by independence. The last two groups are disjoint as well. Thus
```math
n\ge k+(k-t+1)+1+4(t-1)=2k+3t-2\ge 2k+4.
```
Together with $`t<k`$ this proves necessity, including the lower bound of ten without enumerating any graph classes.

## 3. All admissible pairs

Fix $`k\ge3`$, $`n\ge2k+4`$ and put $`d=n-2k-4`$. Enlarge the first clique of §1 from 2 to $`2+d`$, retaining the same rule for edges. The partition into three cliques still bounds the independence number by three. Both alternating triples still work with arbitrary representatives. Every vertex in a nonsingleton clique can switch to another there, the singleton moves still work, and the two singletons still form a maximal pair. The enlarged graph thus has order $`10+d`$ and the same three relevant properties.

Take its disjoint union with $`k-3`$ separate copies of $`K_2`$. A maximum set consists of a maximum triple and one endpoint from each edge. Indeed the sizes add across components, and all componentwise maxima can be selected together. This shows that the independence number is $`k`$, all vertices occur, and every chosen vertex has a replacement within its component. Consequently $`f=k`$. The two singletons together with one endpoint from each edge give a maximal independent set of size $`k-1`$. The order is $`10+d+2(k-3)=n`$, proving sufficiency. The spectrum is for unrestricted finite simple graphs. No connectedness condition is imposed in this last construction.

## 4. Independent control from the shortlist

For comparison, the separate twelve-vertex lead from item 5 also works. Take two sides $`0,\ldots,5`$ and $`6,\ldots,11`$. On each side use just three disjoint edges pairing consecutive labels starting with the even labels. Include every cross edge except $`0\text{–}6`$. This is the complement of two octahedral graphs joined by a bridge.

The only mixed independent pair is $`\{0,6\}`$, and no third vertex can join it. Within a side every independent set extends to a choice of one endpoint from each edge. Thus there are $`2\cdot2^3=16`$ maximum triples, four through each vertex and two through each extendible pair. Switching an endpoint gives the exchange property. The graph is connected since the complete bipartite cross graph with one edge removed is connected. There are $`6+36-1=41`$ edges and maximum degree seven. This check of the scout lead is independent of the proof of minimality.
