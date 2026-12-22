# Proofs

The [README](README.md) has the credits and the checking status. The conjecture was disproved before, by the kogaion project, with the graphs $`S_n`$ below and the same reduction. Each section says whether it is a hand proof or rests on a computation.

## 1. Conventions

Graphs are finite and simple. A *labeling* of a graph with N vertices is a bijection f from the vertices to $`\{1,\dots,N\}`$. $`N(v)`$ is the set of neighbours of v, and $`N[v]=N(v)\cup\{v\}`$. The *open weight* of v is the sum of the labels on $`N(v)`$, the *closed weight* is the sum on $`N[v]`$. A graph is distance antimagic if some labeling has pairwise different open weights.

For $`n\ge3`$:

- $`S_n`$ has the *hubs* $`x_1,\dots,x_n`$ and the *pair vertices* $`y_{ij}`$ for $`1\le i\lt j\le n`$. The neighbours of $`y_{ij}`$ are $`x_i`$ and $`x_j`$. The order is $`n+\binom n2=n(n+1)/2`$.
- $`L_n`$ is $`S_n`$ with a leaf $`z_i`$ at each hub $`x_i`$. The order is $`n(n+3)/2`$.

Both graphs are connected and bipartite. **No two vertices have the same neighbours:** $`N(y_{ij})=\{x_i,x_j\}`$ and $`N(z_i)=\{x_i\}`$ are different sets of hubs. $`N(x_i)`$ is a nonempty set without hubs. For two hubs $`x_i,x_j`$ choose $`k\ne i,j`$. Then $`y_{ik}`$ is a neighbour of $`x_i`$ and not of $`x_j`$.

A set A of integers is a **weak Sidon set** if the sums a + b over all pairs of different elements of A are pairwise different. Its *span* is the largest minus the smallest element. $`\mathrm{len}(n)`$ is the smallest span of a weak Sidon set with n elements.

## 2. The reduction [hand]

**Lemma 1.** (a) If $`S_n`$ is distance antimagic, then $`\{1,\dots,n(n+1)/2\}`$ contains a weak Sidon set with n elements.
(b) If $`L_n`$ is distance antimagic, then $`\{0,1,\dots,n(n+3)/2\}`$ contains a weak Sidon set with n + 1 elements.

*Proof.* Let $`a_i`$ be the label of $`x_i`$. The weight of $`y_{ij}`$ is $`a_i+a_j`$. This proves (a), which is in the write-up of the kogaion project. In (b) the weight of $`z_i`$ is $`a_i=0+a_i`$. So $`\{0,a_1,\dots,a_n\}`$ is a weak Sidon set. ∎

So $`S_n`$ fails if $`\mathrm{len}(n)\ge n(n+1)/2`$, and $`L_n`$ fails if $`\mathrm{len}(n+1)\ge n(n+3)/2+1=(n+1)(n+2)/2`$. This is the same condition for n + 1 in place of n.

## 3. The hand proof

**Lemma 2.** Let $`a_1\lt\dots\lt a_n`$ be the elements of a weak Sidon set. Every positive integer d is a difference $`a_v-a_u`$ for at most two pairs $`u\lt v`$, and at most $`n-2`$ integers d occur twice.

*Proof.* Let $`d=b-a=b'-a'`$ with $`(a,b)\ne(a',b')`$. Then $`a\ne a'`$, $`b\ne b'`$ and $`a+b'=a'+b`$. The sets $`\{a,b'\}`$ and $`\{a',b\}`$ are different, because a is neither a′ nor b. So they cannot both have two elements, that is, $`a=b'`$ or $`a'=b`$. In both cases the two pairs form a progression $`c-d,\,c,\,c+d`$ in the set.

Suppose three pairs have the difference d, with smaller elements $`p\lt q\lt r`$. By the first part $`q=p+d`$, $`r=q+d`$ and $`r=p+d`$, which is impossible.

Suppose $`d\ne d'`$ both occur twice, with the middle elements c and c′. If c = c′, then $`(c-d)+(c+d)=(c-d')+(c+d')`$ would be the same sum for two different pairs. So $`c\ne c'`$. A middle element is neither $`a_1`$ nor $`a_n`$. This leaves $`n-2`$ places. ∎

**Theorem 1.** For every $`n\ge33`$ a weak Sidon set with n elements has span at least $`n(n+1)/2`$. Hence **$`S_n`$ is not distance antimagic for $`n\ge33`$, and $`L_n`$ is not distance antimagic for $`n\ge32`$.** The smallest graph covered is $`L_{32}`$, of order 560.

*Proof.* Let L be the span. Consider the differences $`a_{i+j}-a_i`$ for $`1\le j\le9`$ and $`1\le i\le n-j`$.

*Upper bound.* For fixed j their sum is the sum of the j largest elements minus the sum of the j smallest:

```math
\sum_{i=1}^{n-j}(a_{i+j}-a_i)=\sum_{t=0}^{j-1}(a_{n-t}-a_{1+t})\le\sum_{t=0}^{j-1}(L-2t)=jL-j(j-1),
```

because $`a_{1+t}\ge a_1+t`$ and $`a_{n-t}\le a_n-t`$. Over j = 1, …, 9 this adds up to at most $`45L-240`$.

*Lower bound.* The number of these differences is $`M=9n-45`$. They belong to different pairs. By Lemma 2 no value occurs three times, and the number t of values that occur twice is at most $`q=n-2`$. So their sum is at least $`(1+\dots+(M-t))+(1+\dots+t)`$. This gets smaller when t grows, as long as $`2t\lt M`$. Since $`2q\le M`$, the smallest value is at t = q:

```math
45L-240\ \ge\ \frac{q(q+1)}2+\frac{(M-q)(M-q+1)}2=\frac{(n-2)(n-1)+(8n-43)(8n-42)}2=\frac{65n^2-683n+1808}2 .
```

Suppose $`L\le n(n+1)/2-1`$. Then $`65n^2-683n+2288\le45n^2+45n-90`$, that is

```math
20n^2-728n+2378\le0 .
```

The larger root is $`(728+\sqrt{339744})/40\lt32.8`$. So this is false for $`n\ge33`$. The statements on the graphs follow from Section 2. ∎

**Example, n = 33.** M = 252 and q = 31, so $`45L\ge24531+496+240=25267`$ and $`L\ge562`$. Available are 560.

**Remarks.** With J places instead of 9, and J growing slowly with n, the same proof gives $`L\ge(1-o(1))\,n^2`$, twice what the graph offers. This is the counting method of Erdős and Turán. If one uses the computed values of $`\mathrm{len}(2),\dots,\mathrm{len}(9)`$ in the estimate of the ends, 240 becomes 530, and n = 32 is excluded too (span at least 529, available 527). So $`S_{32}`$ and $`L_{31}`$ also fail [computer-assisted].

**Corollary (every large order).** For every $`N\ge741`$ there is a connected graph with N vertices, no two of them with the same neighbours, that is not distance antimagic.

*Proof.* Choose n with $`n(n+1)/2\le N\lt(n+1)(n+2)/2`$. Then $`n\ge38`$, because $`741=38\cdot39/2`$. Attach a path $`p_1,\dots,p_t`$ with $`t=N-n(n+1)/2\le n`$ vertices to the hub $`x_1`$ of $`S_n`$.

The neighbourhoods of the new vertices are $`\{x_1,p_2\}`$ (or $`\{x_1\}`$ if t = 1), then $`\{p_{i-1},p_{i+1}\}`$, and $`\{p_{t-1}\}`$ for the last one if $`t\ge2`$. They are different from each other. They are different from the old ones too: the pair vertices have two hubs as neighbours, and each hub has a pair vertex as neighbour.

The labels of the hubs form a weak Sidon set with n elements and span at most $`N-1\le(n^2+3n)/2-1`$. As before this gives $`65n^2-683n+2288\le45n^2+135n-90`$, that is $`20n^2-818n+2378\le0`$. The larger root is $`(818+\sqrt{478884})/40\lt37.8`$. So this is false for $`n\ge38`$. ∎

## 4. The graphs with 104 and 105 vertices [computer-assisted]

**Theorem 2.** $`\mathrm{len}(14)=105`$. Hence $`L_{13}`$, of order 104, and $`S_{14}`$, of order 105, are not distance antimagic.

The lower bound is an exhaustive search. For $`L_{13}`$ we need 14 elements in $`\{0,\dots,104\}`$, and for $`S_{14}`$ we need 14 elements in $`\{1,\dots,105\}`$. In both cases the span is at most 104.

*The first search* ([search1.c](search1.c)) places the elements from left to right, starting at 0. When r elements are still to be placed, they form a weak Sidon set themselves. So the next one lies at most at $`104-\mathrm{len}(r)`$. The values len(r) for $`r\le13`$ come from the same kind of search. A position x is forbidden if $`x+a=b+c`$ for three different elements a, b, c already placed.

*The second search* ([search2.cpp](search2.cpp)) looks for 13 different labels in $`\{1,\dots,104\}`$ such that all pair sums are different and none is equal to a label of the set. This is directly the condition for $`L_{13}`$. It uses the same rule for the last elements.

*The third search* ([audit/search3.cpp](audit/search3.cpp)), written by the referee, treats every span from 13 to 105 alone. It places the smallest and the largest element, then the second smallest, the second largest, and so on. It stops a branch only if there are too few free positions, or too few after the following remark: if s is already a pair sum, then x and s − x cannot both be added. Of two mirror images only one is searched. No values of len are used.

All three find nothing up to 104. The third finds one set with span 105, up to reflection:

```math
0,\ 1,\ 6,\ 14,\ 27,\ 44,\ 54,\ 66,\ 69,\ 85,\ 94,\ 101,\ 103,\ 105 .
```

**One size further.** The third program finds no 15 elements with a span from 106 to 119. Smaller spans are impossible since $`\mathrm{len}(15)\gt\mathrm{len}(14)=105`$. So $`\mathrm{len}(15)\ge120`$, and $`L_{14}`$ (order 119) and $`S_{15}`$ (order 120) fail as well. This case was searched by one program only.

**The families before that.** For $`3\le n\le13`$ the graph $`S_n`$ is distance antimagic, and for $`1\le n\le12`$ so is $`L_n`$. [example.py](example.py) finds labelings and checks all weights. So 104 is the smallest order of a counterexample among the $`L_n`$, and 105 among the $`S_n`$ with $`n\ge3`$. This does not say that 104 is the smallest order of a counterexample.

## 5. Closed neighbourhoods and other distances [hand]

For a set D of distances let $`N_D(v)`$ be the set of all vertices whose distance from v lies in D. The conjecture for D says: if all sets $`N_D(v)`$ are different, some labeling has pairwise different sums over them. D = {1} is the open case, D = {0, 1} the closed one.

Let G be one of the counterexamples of Sections 3 and 4, with n hubs: $`S_n`$, $`L_n`$, or $`S_n`$ with a path. In all cases $`n\ge5`$.

**Theorem 3.** The complement H of G is connected and has diameter 2. For D = {0, 1} and also for D = {2}, all sets $`N_D(v)`$ in H are different, but no labeling of H has pairwise different sums over them.

*Proof.* Two adjacent vertices of G always have a common non-neighbour in G: for $`x_i,y_{ij}`$ and for $`x_i,z_i`$ take a hub that is different from $`x_i`$ and $`x_j`$. For $`x_1,p_1`$ and for $`p_i,p_{i+1}`$ take $`x_2`$. So two vertices that are not adjacent in H have a common neighbour in H, and the diameter of H is 2. Hence in H the vertices at distance exactly 2 from v are the G-neighbours of v. And $`N_H[v]`$ is the set of all vertices outside $`N_G(v)`$. The sum over it is N(N + 1)/2 minus the open weight of v in G. Both sums coincide for two vertices if and only if the open weights in G coincide. ∎

So the closed version has connected counterexamples of the orders 104 and 105 and of every order $`N\ge741`$. That closed and open neighbourhoods are exchanged by the complement is also noted in Section 5 of Axenovich, Caro and Yuster.

**A second form.** Let G be $`S_n`$ or $`L_n`$ from above, and let $`G^+`$ be G with all edges added between vertices that are not hubs. The closed weight of such a vertex y in $`G^+`$ is a fixed number, the sum over all labels outside the hubs, plus the open weight of y in G. The proofs in Sections 2 to 4 use only the weights of vertices outside the hubs: in every labeling of G two of these are equal. So no labeling of $`G^+`$ has different closed weights. The closed neighbourhoods are different:

- two vertices y, y′ outside the hubs have different sets of hubs as neighbours;
- $`N[x_i]`$ contains only the hub $`x_i`$;
- $`N[x_i]=N[y]`$ would need $`y=z_i`$. But $`N[z_i]`$ contains all pair vertices, and $`N[x_i]`$ does not contain $`y_{jk}`$ for $`j,k\ne i`$.

For $`L_{13}`$ this graph has 4264 edges.

**D = {0, 2}.** The complement of $`G^+`$ is a counterexample. For this we need again that two adjacent vertices of $`G^+`$ have a common non-neighbour. For two vertices outside the hubs, take a hub that is adjacent to neither. They are adjacent to at most four hubs, and $`n\ge5`$. For y and an adjacent $`x_i`$, take another hub not adjacent to y. So the complement has diameter 2, and in it the vertices at distance 0 or 2 from v form the set $`N_{G^+}[v]`$. ∎

## 6. Maximum degree O(log N) [hand, existence only]

The argument is a first-moment argument in the style of Bollobás and Pikhurko and of Axenovich, Caro and Yuster.

**Lemma 3.** If m independent draws are made from one probability distribution on at most V values, $`m\le V`$, then they are pairwise different with probability at most

```math
\prod_{j=0}^{m-1}\Bigl(1-\frac jV\Bigr)\le\exp\Bigl(-\frac{m(m-1)}{2V}\Bigr).
```

*Proof.* The probability is $`m!\,e_m(p_1,\dots,p_V)`$, where $`e_m`$ is the elementary symmetric polynomial. By Maclaurin's inequality $`e_m(p)\le\binom Vm V^{-m}`$. ∎

**Lemma 4.** Let X be a set of k hubs, $`M=\binom kr`$, and let F be a uniformly random family of m different r-subsets of X, $`m\le M`$. Let V be at least the number of possible sums of r different labels from $`\{1,\dots,N\}`$, and $`m\le V`$. Then the expected number of injective maps $`a:X\to\{1,\dots,N\}`$ with pairwise different sums over the sets of F is at most

```math
N(N-1)\cdots(N-k+1)\ \prod_{j\lt m}\Bigl(1-\frac jV\Bigr)\Big/\prod_{j\lt m}\Bigl(1-\frac jM\Bigr).\qquad\text{(1)}
```

*Proof.* Fix a. Draw m sets independently and uniformly from the M subsets. They are different with probability $`\prod_{j\lt m}(1-j/M)`$. If their sums are different, the sets are different. So the probability of different sums, given different sets, is the quotient of the two probabilities. Lemma 3 bounds the first one. ∎

The sum of r different labels lies between $`r(r+1)/2`$ and $`rN-r(r-1)/2`$, so $`V=r(N-r)+1`$ is allowed.

**Theorem 4.** There are a constant C and connected graphs of arbitrarily large order N, no two vertices with the same neighbours, with maximum degree at most $`C\ln N`$, that are not distance antimagic. All but $`O(N/\ln N)`$ of their vertices have degree 2.

*Proof.* Take a random graph with k vertices and $`m=\lceil8k\ln k\rceil`$ edges, and subdivide every edge. This is the case r = 2 with $`N=k+m`$. The labels of the k hubs must have different sums over the edges.

Here $`V\le2N`$. So the numerator product in (1) is at most $`\exp(-m(m-1)/(4(k+m)))=\exp(-(2-o(1))k\ln k)`$. The denominator is $`\exp(-O(m^2/M))=\exp(-O(\ln^2k))`$. The number of maps is at most $`N^k=\exp((1+o(1))k\ln k)`$. So (1) tends to 0, and with probability tending to 1 no map works.

The mean degree of a hub is about $`16\ln k`$. By Chernoff bounds all hub degrees lie between 2 and $`48\ln k`$ with probability tending to 1. The random graph is connected with probability tending to 1, because m is far above $`\tfrac12k\ln k`$. So for large k all this happens together for some graph. Two hubs have at most one common neighbour and at least two neighbours each, so their neighbourhoods are different. For the other pairs of vertices this is clear. The number of hubs is $`k=O(N/\ln N)`$. ∎

**Remark: this estimate gives nothing for bounded degree.** Let $`r\ge2`$, let m vertices outside a set of k hubs have r-subsets of the hubs as neighbourhoods, and let every hub have at most Δ neighbours. Then $`rm\le k\Delta`$ and $`N\ge k+m`$. In (1) we have $`V=r(N-r)+1\ge rm`$, so $`m/V\le1/r\le1/2`$. From $`-\ln(1-x)\le x+x^2`$ for $`0\le x\le1/2`$ we get

```math
-\sum_{j\lt m}\ln\Bigl(1-\frac jV\Bigr)\le\frac{m^2}{2V}+\frac{m^3}{3V^2}\le\frac{m^2}V\le\frac mr .
```

And $`N(N-1)\cdots(N-k+1)\ge(N/e)^k`$. So (1) can be less than 1 only if $`m/r\gt k(\ln N-1)`$, which means $`\Delta\gt r^2(\ln N-1)`$. This is a limit of the estimate. It says nothing about graphs of bounded degree themselves.

## 7. Regular graphs [hand, existence only]

**Theorem 5.** There are connected regular graphs with pairwise different closed neighbourhoods and no labeling with pairwise different closed weights. There are also connected regular graphs, no two vertices with the same neighbours, that are not distance antimagic. In both cases the order can be arbitrarily large.

*Proof.* Let k be even and large, $`m=\lfloor k^{5/2}\rfloor`$, $`d=m+3`$ and $`N=m+k+2kd`$. Let X be a set of k hubs and Y a set of m further vertices.

*(i) The sets.* We choose m different 4-subsets $`S_y`$ of X, one for each y in Y, such that

- no injective map $`X\to\{1,\dots,N\}`$ has pairwise different sums over them, and
- every hub lies in at least one $`S_y`$.

For large k this is possible. We use (1) with r = 4. For large k the number of possible sums is less than $`4N\le16km`$. So the numerator product is at most $`\exp(-(1-o(1))\,m/(32k))`$, and here $`m/k`$ is about $`k^{3/2}`$. The number of maps is at most $`N^k=\exp(O(k\ln k))`$. The denominator is $`\exp(-O(m^2/k^4))=\exp(-O(k))`$. So (1) tends to 0. A given hub lies in none of m random sets with probability at most $`(1-4/k)^m`$, and also $`k(1-4/k)^m`$ tends to 0.

*(ii) The graph G.* Y is a clique, X is independent, and y is adjacent to the four hubs in $`S_y`$. So y has degree $`m-1+4=d`$. A hub x has $`D_x`$ neighbours in Y, with $`1\le D_x\le m\lt d`$.

Let W consist of the vertices (i, 0) and (i, 1) for i modulo kd. Join (i, 0) to (i + j, 1) for $`0\le j\le d-1`$. This is a bipartite graph in which all degrees are d. Put

```math
T=\sum_{x\in X}(d-D_x)=kd-4m .
```

T is even because k is even, and $`T/2\le kd`$. Delete T/2 of the edges between (i, 0) and (i, 1). They have T different ends, and each of them has lost one edge. Join each of these ends to one hub, so that the hub x gets exactly $`d-D_x`$ of them. Now every vertex has degree d, and the order is N.

*(iii) G is connected.* Y is a clique, and each hub has a neighbour in Y and at least three neighbours in W. W stays connected by the edges with j = 1 and j = 2: they join (i, 0) to (i + 1, 1) and to (i + 2, 1).

*(iv) The closed neighbourhoods are different.* Vertices with the same closed neighbourhood are adjacent. We go through the adjacent pairs.

- y and y′ in Y: $`S_y\ne S_{y'}`$.
- y in Y and x in X: x has neighbours in W, and y has none.
- x in X and w in W: x has a neighbour in Y, and w has none.
- w and w′ in W: w has at least $`d-1\ge2`$ neighbours in W. So it has a neighbour u ≠ w′ there. u and w′ lie on the same side of the bipartite graph, so u is not in $`N[w']`$.

*(v) There is no labeling.* The closed weight of y is the sum over all of Y plus the sum over $`S_y`$. By (i) two of these sums over the $`S_y`$ are equal.

*(vi) The open version.* Take the complement of G. It is regular. The open neighbourhood of v in it is the set of all vertices outside $`N_G[v]`$. So the neighbourhoods are different and no labeling gives different open weights. It is connected: in it every vertex of W is adjacent to all of Y, and a hub misses only $`d-D_x`$ vertices of W, so it has a neighbour in W. ∎

[constructions.py](constructions.py) builds the graph for three small pairs (k, m) and checks the degrees, the connectivity and the neighbourhoods, for G and for its complement. For such small k condition (i) is not expected to hold and is not tested. No explicit order is stated.

## 8. What follows from Axenovich, Caro and Yuster

They label the vertices of a hypergraph with positive integers so that different edges have different sums, and write $`s(H)`$ for the smallest possible value of the largest label. For graphs, $`s^*(n)`$ is the corresponding number for the sums over closed neighbourhoods, in the worst case over all graphs with n vertices. Their Corollary 1 (p. 3 of the arXiv version) says that $`s^*(n)\ge n^{2-\varepsilon}`$ for every ε > 0 and all large n.

To get the conjecture itself, the closed neighbourhoods must all be different. This can be read off from their Lemmas 1 and 2:

- *Lemma 2 with r = 2:* for each n there is a graph H with n vertices, $`|E(H)|=\Theta(n^{3/2}\sqrt{\ln n})`$ and $`s(H)\ge cn^2`$.
- *The construction in the proof of Lemma 1:* let A be a clique with one vertex for each edge of H, and B the independent set of the n vertices of H. Join each vertex of A to the two ends of its edge.

The resulting graph has $`|A|+|B|=o(n^2)`$ vertices. If a labeling has different sums on the closed neighbourhoods of A, then its restriction to B has different sums over the edges of H. So some label is at least $`cn^2`$. For large n this is more than the number of vertices. The closed neighbourhoods are all different: two vertices of A belong to different edges, two vertices of B are not adjacent, and a vertex of A has two vertices of B in its closed neighbourhood, while a vertex of B has one.

So the closed version fails for some large graphs. In their Section 5 (p. 18) the authors remark:

> Note that a similar problem defined on open neighbourhoods of the vertices of a graph is equivalent to the setting we considered on the complement $`\overline{G}`$ of the graph $`G`$.

So the original conjecture fails as well, in the complement. They give no explicit graph and do not mention distance antimagic labelings. The kogaion project uses the same Lemma 2 for a second proof, with subdivided random graphs. Its write-up also names a further derivation, from Corollary 1 and the complements of the graphs of Lemma 1, and says that it was not checked there. That is the route of this section.

## 9. Graphs with at most 11 vertices [computer]

**Theorem 6.** Every graph with at most 11 vertices in which no two vertices have the same neighbours is distance antimagic. By complements, every graph with at most 11 vertices and pairwise different closed neighbourhoods has a labeling with pairwise different closed weights.

| order | graphs with different neighbourhoods | connected among them |
|---|---:|---:|
| 1 to 8 | 1, 1, 2, 5, 16, 78, 588, 8047 | 1, 1, 1, 3, 11, 61, 507, 7442 |
| 9 | 205,914 | 197,772 |
| 10 | 10,014,882 | 9,808,209 |
| 11 | 912,908,876 | 902,884,343 |

*First program* ([orders/smallorders.c](orders/smallorders.c), [orders/order11.c](orders/order11.c)). All graphs up to order 10 are generated by adding a vertex of maximum degree and removing isomorphic copies. Their numbers agree with the known ones, 12,005,168 at order 10. At order 11 every such extension is tested, without removing copies. Nothing can be missed, because a graph of order 11 without a vertex of maximum degree is on the list for order 10. Labelings are found by random exchanges.

*Second program* ([audit/orders.cpp](audit/orders.cpp), by the referee). It adds a vertex of minimum degree, removes copies in another way, and tries 512 fixed permutations.

In both programs each success is a permutation of 1, …, N for which the weights are compared directly, and no graph was left over. Both test 1,859,461,835 extensions at order 11. The numbers of extensions with different neighbourhoods are 1,668,888,606 and 1,669,395,273. They differ because the same graph can appear a different number of times.

*Completeness.* The referee's program weights each extension by the number of its labeled copies. The sum is exactly $`2^{55}`$, the number of all graphs on 11 labeled points. The numbers in the table for order 11 come from a formula with cycle indices ([audit/count.py](audit/count.py)). The first of them is also given in the kogaion write-up, where order 11 is named as feasible but was not attempted.

Orders up to 10 were done before, see the README. The labelings are not stored.
