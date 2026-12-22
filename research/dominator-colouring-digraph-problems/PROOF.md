# Reversing an oriented tree can change its dominator chromatic number

**With notes on four questions of Michael Cary.** §2 gives a counterexample to a published theorem. §3 answers one reading of Problem 8. §5 finds the largest subgraph discrepancy for connected pairs with an $n$-vertex host, $n\ge4$. It is $n-3$ with inherited directions and $\lfloor(n-1)/3\rfloor$ with independent minimisation. §6 is a remark on Problem 9. §7 is a recurrence for trees, kept as a tool for the checks. The [README](README.md) says which parts were known before.

The arguments are hand proofs except where explicitly marked as citations. The second discrepancy bound uses a published classification that includes a computer search. The separate exact checks in §8 are tests. Nothing here has been checked in Lean.

## 1. Definitions and questions · citations

[D] Michael Cary, [*Dominator colorings of digraphs*](https://pisrt.org/psrpress/j/odam/2020/2/5/dominator-colorings-of-digraphs.pdf), Open J. Discret. Appl. Math. **3**(2) (2020), 50–67. [T] Michael Cary, [*Dominator Chromatic numbers of orientations of trees*](https://pisrt.org/psrpress/j/odam/2021/1/dominator-chromatic-numbers-of-orientations-of-trees.pdf), ibid. **4**(1) (2021), 4–11. We use the printed pagination and reset mathematical typography.

We take nonempty finite simple undirected graphs $G$ and orient each edge exactly once to obtain $D$. So opposite arcs between two vertices are excluded, except where we say otherwise. Connectivity is weak, as for the underlying graph. [D], p. 51, states the convention that all digraphs are "simple, loopless, and connected unless specified otherwise". Accordingly we require both members of a discrepancy pair to be connected. A colouring is a partition into nonempty independent sets. Write $`N^+(v)=\{w:v\to w\}`$. Every vertex of positive out-degree must **see** a class, meaning that the entire class lies in $N^+(v)$. **Sinks are exempt** and may share colours. This is explicit in [D], pp. 50–52. Definition 1 of [T], p. 5, literally requires every vertex to see a class. Then no orientation of any finite nonempty tree would qualify, since following outgoing arcs in a finite acyclic digraph must end at a sink. We use [D], consistent with the positive-out-degree test in the proof of [T], Lemma 14. The class that a vertex sees must lie in its out-neighbourhood, as both papers say. In particular a vertex cannot use its own singleton class.

Write $c(D)$ for the fewest colours with directions fixed, and $m(G),M(G)$ for the minimum and maximum of $c(D)$ over orientations. Write $\chi(G)$ for the ordinary chromatic number. The notation $\chi_d$ in [D], pp. 51 and 53, explicitly prioritises $m$, while the fixed examples on p. 54 and the variation in §6 of [D] require $c$. We keep both readings throughout.

The following questions appear in [D], [§7, p. 66](https://pisrt.org/psrpress/j/odam/2020/2/5/dominator-colorings-of-digraphs.pdf#page=17).

> **Problem 8.** Which digraphs have dominator chromatic number $n$.

Problem 8 comes with a lead-in: "Alternatively, we can attempt to generalize Theorem 3 in the following manner." Theorem 3 characterises dominator chromatic number **two**. We read $n$ as the order of $D$. If $n$ is meant as an arbitrary integer, generalising Theorem 3, our result settles only the extremal case $n=|V(D)|$.

> **Problem 9.** Are there families of digraphs which satisfy $\limsup_{n\to\infty}\frac{\chi_d(D)}{\Delta(D)}=r$ for some $r\in\mathbb R$? What are they? And if so, is this phenomenon related to $\varsigma^\star(D)$?

> **Problem 11.** Which families of graphs and subgraphs admit a positive dominator discrepancy $\delta(D,H)$?

The direction in [T], [§5, p. 10](https://pisrt.org/psrpress/j/odam/2021/1/dominator-chromatic-numbers-of-orientations-of-trees.pdf#page=7), is unnumbered.

> Possible directions to extend the results in this paper could include finding an explicit minimum dominator chromatic number over all orientations of caterpillars and finding explicit dominator chromatic numbers for specific caterpillars with respect to their central paths.

## 2. Reversing all arcs of a tree · hand proof

[T], [Theorem 8, p. 7](https://pisrt.org/psrpress/j/odam/2021/1/dominator-chromatic-numbers-of-orientations-of-trees.pdf#page=4), reads (typography normalized):

> Let $T$ be an orientation of a tree and let $T^-$ be $T$ with the orientation of every arc reversed. Then $\chi_d(T)=\chi_d(T^-)$.

Here the direction is fixed, so $\chi_d$ is our $c$. **The statement is false.** Take the five-vertex tree $T$ with arcs
```math
0\to1,\qquad 1\to2,\qquad 1\to3,\qquad 4\to3 .
```

* **$`c(T)=3`$.** Vertex 0 has the single out-neighbour 1, and vertex 4 has the single out-neighbour 3. So $`\{1\}`$ and $`\{3\}`$ must be classes, and a third class is needed for the other vertices. The classes $`\{1\},\{3\},\{0,2,4\}`$ work: 0 sees $`\{1\}`$, both 1 and 4 see $`\{3\}`$, and 2 and 3 are sinks.
* **$`c(T^-)=4`$.** The arcs are $`1\to0`$, $`2\to1`$, $`3\to1`$, $`3\to4`$. Vertex 1 has the single out-neighbour 0, and vertex 2 has the single out-neighbour 1. So $`\{0\}`$ and $`\{1\}`$ must be classes. The vertices 3 and 4 are adjacent and need two further classes. The classes $`\{0\},\{1\},\{2,3\},\{4\}`$ work.

No tree with fewer than five vertices gives a counterexample. This is an exact enumeration of all orientations ([reversal.py](reversal.py)).

**The convention.** Sinks are exempt here, as in [D]. Definition 1 of [T], read literally, cannot be met at a sink. If a vertex could use its own singleton class, both costs in this example would be 3. The theorem fails under that convention too, first at order six: the path $0,1,2,3,4,5$ with arcs $1\to0$, $1\to2$, $3\to2$, $3\to4$, $4\to5$ costs 3, with classes $`\{4\},\{0,2\},\{1,3,5\}`$. Its reverse costs 4. Indeed, in the reverse, each of the vertices 0, 4 and 5 has a single out-neighbour, 1, 3 and 4 respectively. So one of 0, 1, one of 3, 4 and one of 4, 5 is a singleton class. With two singletons, the second is $`\{4\}`$, and the remaining vertices contain the edge $2,3$, so four classes are needed. With three or more singletons there are at least four classes, since other vertices remain. If in addition every sink had to see a class, the path $0\to1\leftarrow2$ would cost 2 and its reverse 3. These two extra examples were found while this folder was prepared. The referee did not see them.

**What else is affected.** [T], Lemma 10, p. 8, invokes Theorem 8 for generalized stars with a single source or a single sink. Lemmas 3 and 4 of [T] already give these two cases, so Lemma 10 is not affected. Corollary 5 (in-trees and out-trees) comes before Theorem 8 and stands.

## 3. Problem 8, for $n=|V(D)|$ · hand proof

**Fixed directions.** Mark $w$ whenever $`N^+(v)=\{w\}`$ for some $v$. Then
```math
c(D)=n \quad\Longleftrightarrow\quad
\text{the unmarked vertices form a clique in }G .
```
This includes cliques of size zero or one. Every marked vertex has to be a singleton since its predecessor must see a whole class. A clique among the remaining vertices forces all colours distinct, which always works. Conversely suppose two unmarked vertices $a,b$ are nonadjacent. Give them one colour and every other vertex its own. A nonsink with no singleton out-neighbour has its out-neighbourhood contained in $`\{a,b\}`$. It cannot have just one of them by the marking rule. Hence it sees the pair. (Merging nonadjacent vertices in this way is close to Kazemi, [arXiv:1307.7486](https://arxiv.org/abs/1307.7486), Theorems 3.3 and 3.4, for undirected total dominator colouring.) Counting induced edges against $\binom{u}{2}$ for $u$ unmarked vertices gives a linear-time test. The equivalence even allows opposite arcs together, counting underlying edges only once.

**Minimum over orientations.** $m(G)=n$ exactly for complete graphs. Necessity follows by directing all incident edges out of any nonadjacent pair. They become unmarked sources and can merge. Sufficiency is ordinary properness.

**Prior cases · citation.** [D], Propositions 1–2 (p. 54), repeated as 3–4 (pp. 55–56), already give $n$ for the directed path and cycle. There is respectively one unmarked vertex or none. Observation 3 (p. 64) gives tournaments, hence the complete-graph direction. Figures 5–6 (pp. 54–55) show why having a Hamiltonian directed path or cycle alone is insufficient. The compulsory singleton rule appears in [D], p. 58, and in §2 of Cary's [path algorithm](https://pisrt.org/psr-press/journals/easl/05-vol-3-2020-issue-3/a-linear-algorithm-for-minimum-dominator-colorings-of-orientations-of-paths/).

## 4. Neighbourhood covers · hand proof

Let $h(D)$ be the smallest size of a set meeting every **nonempty** $N^+(v)$. Let $\iota(G)$ be the isolation number, the smallest size of $S$ such that $G-N[S]$ has no edges. Equivalently each edge has an endpoint adjacent to a member of $S$ (if one endpoint is in $S$, use the other). Then
```math
h(D)\le c(D)\le h(D)+\chi(G),\qquad
\min_D h(D)=\iota(G),\qquad
\iota(G)\le m(G)\le\iota(G)+\chi(G).\qquad\text{(1)}
```

Choose one class seen by each nonsink. One representative from each distinct chosen class gives a hitting set. Conversely colour the members of a hitting set individually, with fresh colours for an ordinary colouring of the rest. A hitting set isolates since every edge has a tail. For the reverse direction start with an isolating set $S$. Direct edges crossing into $S$ towards $S$ and orient edges inside $S$ arbitrarily. In $G-S$ direct each edge from an endpoint adjacent to $S$, breaking ties arbitrarily. Every nonsink now sees a member of $S$. In particular
```math
m(G)\le |S|+\chi(G-S),\quad \chi(\varnothing)=0.\qquad\text{(2)}
```
If there is a source, no chosen class contains it, so $c(D)\ge h(D)+1$. A source exists in every nonempty oriented tree by following incoming arcs backwards. Thus on trees each cost is just one or two more than the corresponding cover size.

## 5. Problem 11 · sharp discrepancies for connected pairs

For an oriented subgraph $H\subseteq D$ use $c(H)-c(D)$ with arcs inherited. For underlying connected graphs $F\subseteq G$ use $m(F)-m(G)$ with optimisation independent. Subgraphs may omit vertices or edges. This extends the sign convention of [D], pp. 53–55, to nonpositive values. With $n$ host vertices, $n\ge4$, we prove
```math
\boxed{\max_{D,H}\big(c(H)-c(D)\big)=n-3,\qquad
\max_{G,F}\big(m(F)-m(G)\big)=\left\lfloor\frac{n-1}{3}\right\rfloor .}
```
Both are attained with connected spanning subgraphs. For $n\le3$ no positive gap is possible. In particular each positive integer occurs under each reading. A classification of every positive pair remains outside these results.

**Scope.** Two conditions matter.

* *Connected pairs.* The second formula fails for disconnected subgraphs. For $t$ disjoint edges inside $K_{t,t}$ the gap is $(t+1)-2=t-1$, which exceeds $\lfloor(2t-1)/3\rfloor$ from $t=3$ on. The referee notes that the first bound $n-3$ needs no connectedness of $H$.
* *No opposite arcs.* If opposite arcs are allowed, orient every edge of a balanced or nearly balanced complete bipartite host both ways. The host costs two and contains a spanning directed path of cost $n$, so the gap is $n-2$.

### Fixed bound · hand proof

A host of cost at least three gives the bound at once. For a connected orientation of cost two and order at least two, the two classes $X,Y$ must give a complete bipartite graph directed uniformly, as in [D], Theorem 3, p. 64. Indeed if $x\to y$ then $x$ sends to all of $Y$. No vertex of $Y$ can send to all of $X$ since it cannot send to $x$. So all of $Y$ are sinks and by connectivity each vertex of $X$ sends to all of $Y$. The converse uses the two parts as colours.

A smaller subgraph has cost at most $n-1$. In a spanning subgraph, if $|X|\ge2$ two sources can merge by §3. If $|X|=1$ a connected spanning subgraph retains every edge. Thus a two-colour host also gives gap at most $n-3$. For equality put vertices $1,\ldots,n$ into three residue classes modulo three. Include all arcs from each class to its successor and no others. These classes work and a triangle forces three colours. The spanning directed path in numerical order costs $n$ by §3, already [D], Proposition 1.

### Both readings on a bipartite family · hand proof

Take **any** connected bipartite core on $x_1,\ldots,x_k$, $k\ge1$. Add $x_i y_i,y_i z_i$ for every $i$, and $`s\in\{0,1,2\}`$ extra leaves at $x_1$. Call the result $F$. Complete its bipartition to make the host $G$. Orient uniformly from the side opposite $x_1$ to the side containing it, and restrict this to $F$. Then
```math
m(G)=c(D)=2,\qquad
m(F)=c(H)=
\begin{cases}k+1 & s=0,\\ k+2 & s>0.\end{cases}
```

For the upper bound colour all sources alike. In each triple the sinks are either $y_i$ alone or $x_i,z_i$ together. Give them one private colour per triple. Each source in a triple sees its triple's sink class. When $s>0$, split $x_1,z_1$ into two singletons, so the extra sources see $x_1$.

For the lower bound orient $F$ arbitrarily. The tail of $y_i z_i$ must see a class $B_i$ contained in its own triple. Thus $k$ distinct classes are required, each missing at least the tail of that edge. These missed vertices cannot belong to any $B_j$, giving at least one further class. If equality $k+1$ holds, all remaining vertices form one independent class $R$. In each triple the proper two-colouring by $B_i,R$ forces $`B_i=\{y_i\}`$ or $`\{x_i,z_i\}`$.

If $s>0$, every extra leaf lies in $R$, hence $`B_1=\{x_1,z_1\}`$. Its witness on $y_1 z_1$ must be $y_1$, so $y_1\to x_1$. An extra leaf cannot point to $x_1$ because $x_1$ is not singleton. Consequently $x_1$ is a nonsink. It misses $y_1\in R$ and cannot see any $B_i$ since each contains $y_i$ or $z_i$ for $i\ne1$, while $B_1$ contains $x_1$ itself. This contradiction proves the extra unit.

The resulting gaps for $n=3k+s$ are $k-1,k,k$ respectively. For $k=1,s=1$ the example is exactly Cary's $P_4$ in $C_4$ up to reversal of the path indexing ([D], Lemma 1, p. 53). For $k=2,s=0$ the subgraph is $P_6$, the explicit exception in [D], Theorem 1. Its uniform orientation has the out-degree sequence $`\{0,2,0,2,0,1\}`$ up to indexing, also treated in §2 of Cary's path algorithm.

### Upper bound for independent minima · citations and hand proof

**Citations.** We use Geoffrey Boyer and Wayne Goddard, [*Disjoint Isolating Sets and Graphs with Maximum Isolation Number*, v2](https://arxiv.org/pdf/2401.03933) (2024), abbreviated BG. Theorem 1, p. 2, credits Caro–Hansberg and independently Żyliński for $\iota(F)\le |V(F)|/3$ for connected graphs except $K_2,C_5$. Theorem 11, p. 7, classifies equality as the family of Lemańska–Mora–Souto-Salorio described on p. 5 or one of fourteen graphs in Figure 2, p. 6. This citation includes BG's computer enumeration in Lemma 12. We use the classification as published mathematical input, without independently certifying its completeness.

**Hand proof.** Put $f=|V(F)|$. Since $m(G)\ge\chi(G)\ge\chi(F)$, it suffices to prove
```math
m(F)-\chi(F)\le \lfloor(f-1)/3\rfloor .\qquad\text{(3)}
```
It holds trivially for $K_1,K_2$. Two vertices at distance two on $C_5$ dominate it and leave a bipartite remainder. Hence (2) gives at most four colours, enough since $\chi(C_5)=3$. In fact three suffice as shown below. Otherwise (1) and BG Theorem 1 suffice unless $f=3k$ and $\iota(F)=k$.

First take the main family in BG. Each vertex of a connected base, called a hook, has its own disjoint $K_2$ or $C_5$ attached by edges from that hook to a nonempty set of pendant vertices, with no other edges to that pendant. For a five-cycle the attachment set is not a vertex cover. Select every hook and, in each five-cycle, label a neighbour of the hook 0 in cyclic order and select vertex 2. This gives $k$ vertices. All edges incident to hooks are covered, as are the pendant edges. Indeed on the five-cycle vertices $1,2,3$ lie in the selected vertex's closed neighbourhood and 0 neighbours the hook. The remaining graph after removing just the selected vertices is bipartite (edges and four-vertex paths). Thus (2) gives $k+2$, enough if $\chi(F)\ge3$. If $F$ is bipartite, every pendant must be a single edge attached by just one endpoint, so the preceding triple construction with $s=0$ gives $k+1$.

For the exceptions the six-cycle has cost at most three. Orient from odd to even on $0,\ldots,5$ and use the odds, $`\{0,2\}`$ and $`\{4\}`$. Every other exception contains a triangle or a five-cycle or a nine-cycle, so it suffices by (2) to select $k$ isolating vertices leaving a bipartite graph. Here are explicit certificates using BG Figure 2, p. 6, including every choice of dashed edges up to symmetry.

| Order and drawing | Selected set | Remaining graph or bipartition check |
|---|---|---|
| 6, two triangles | left and right tips | four-cycle |
| 9, I | $v_1,v_3,v_7$ | edge $04$ and path $5,2,6,8$ |
| 9, IIA | $v_0,v_3,v_6$ | edges $12,45,78$ |
| 9, IIB | $v_0,v_2,v_6$ | edges $34,78$ and two isolates |
| 12 | both B vertices in each half | four C vertices on a subgraph of a square, and two disjoint A–A edges |

In the first row the tips dominate their triangles. In the three nine-vertex rows the respective selected vertices have neighbours covering the unselected indices in groups $(0,2),(4,5,6),(8)$, then $(1,8),(2,4),(5,7)$, then $(1,4,5,8),(3),(7)$. In the last row each A and C has a B neighbour. Thus all sets even dominate, and optional edges do not spoil the indicated bipartitions. This proves (3). Since $f\le n$, the second maximum follows. For $n\le3$ the same inequality rules out positive minimum gaps. In the fixed case the two-colour characterization leaves only a uniformly oriented edge or three-vertex path as possible hosts of cost two, neither with a costlier connected subgraph.

### What was already known · citations and hand checks

[D], Lemma 1 and the discussion on pp. 53–55, already give nonmonotonicity, the cycle with an added universal sink and the question of maximum discrepancies. In Figures 3–4, p. 52, the directed $C_6$ in this host has gap $6-3=3$. In general the host has cost $\chi(C_\ell)+1$ under **both** readings. Colour the rim properly and use the universal sink as a singleton. Properness forces the reverse inequality. Thus the fixed gap on a directed rim is $\ell-\chi(C_\ell)-1$, already unbounded.

For independently minimised orientations, [D], Theorem 2, p. 62, gives $m(C_\ell)=\lceil\ell/4\rceil+2$ with exceptions $C_4,C_5,C_6$ of costs $2,3,3$. Hence the same idea already yields unbounded gaps and all positive sizes on even rims $\ell=4(k+1)$ for $k\ge1$. The indicated start at seven on p. 53 needs care. The minimum gap is zero at both six and seven, and positive for even $\ell\ge8$ and odd $\ell\ge9$ by that theorem. For a direct check on $C_5$, use the classes $`\{0\},\{1,3\},\{2,4\}`$, with $1,4\to0$, $2\to1,3$ and $4\to3$. For $C_7$, the lower bound of four also follows directly. With three colours a proper partition of seven has a class of size at least three, invisible to every vertex. If there is a singleton, the sizes must be $1,3,3$, and its two neighbours cannot cover all edges as tails. Otherwise the sizes are $2,2,3$, each pair visible to at most one vertex, again too few possible tails. Four suffice by (2) with two isolating vertices at distance three and a bipartite remainder.

## 6. Problem 9 · a remark

**The values follow from Cary's own count.** [T], Lemma 3, p. 5, gives $c=n-\ell+1$ for an in-tree with $n$ vertices and $\ell$ leaves. Take a path of $h\ge2$ vertices, attach $d-1$ leaves to its first vertex and one leaf to its last, and direct everything towards the last vertex. For $d\ge3$ the maximum degree is $d$, and the cost is $h+1$. With $h=\max(2,\lfloor rd\rfloor)$ the ratio $(h+1)/d$ tends to $r$ as $d\to\infty$, for any real $r\ge0$. So every nonnegative real occurs as a limit. We claim nothing new for this.

The rest of this section is a longer version. It covers all three meanings of degree and the minimum over orientations at once, and [examples.py](examples.py) tests its constructions.

### Which families have finite limsup? · hand proof

The line after Problem 9 allows $d=\Delta(G),\Delta^+(D)$ or $\Delta^-(D)$. Use graphs with edges. For the minimum reading with a directional denominator take the degree of the indicated orientation and minimise the numerator independently. The constructions also work if one takes the largest possible directional maximum over orientations, which equals $\Delta(G)$.

For any sequence, the limsup is finite **exactly** when $h(D)=O(d)$ for $c$, or $\iota(G)=O(d)$ for $m$. Indeed $\chi(G)\le 2d+1$ in all three cases. Every induced subgraph on $s$ vertices has at most $sd$ edges by summing degrees of the specified kind, hence a vertex of degree at most $2d$. Remove such vertices successively and colour greedily in reverse order. Now use (1). This is a reformulation in terms of covers, not a list of families. If $\chi(G)=o(d)$, the limsup itself is that of $h(D)/d$ or $\iota(G)/d$, respectively.

### All values · hand proof

Fix any real $r\ge0$. Take a path $0,\ldots,4j$ with $a$ new leaves at $0$ and $b$ at $4j$. For all sufficiently large orders $n$ set
```math
j=1+\left\lfloor\frac{rn}{4r+2}\right\rfloor,\quad
a=\left\lfloor\frac{n-4j-1}{2}\right\rfloor,\quad
b=n-4j-1-a .
```
Then $a,b=n/(4r+2)+O(1)$, $j/a\to r$, and $a,b\ge1$. Direct the left leaf edges from the hub to the leaves and the right ones from the leaves to the hub. All three degrees are $a+O(1)$, tending to infinity, regardless of the path directions.

We claim that one orientation $D_L$ with these leaf directions satisfies
```math
c(D_L)=m(G)=j+3 .
```
For the upper bound take $`S=\{1,5,\ldots,4j-3\}\cup\{4j\}`$. The neighbours of $S$ cover all edges. In fact the gaps between successive selections are four or three edges, so every edge between them has an endpoint next to a selection. Vertex 0 neighbours 1 and the right leaves neighbour $4j$. Use (2), with singleton colours on $S$ and two fresh colours on the rest by parity, giving leaves the parity opposite their hub. The rule there directs the right leaves into $4j$ and the left hub to its leaves. Thus the degrees may be measured on the minimising orientation itself.

For the lower bound retain one leaf at each end, obtaining $P_{4j+3}$. The leaf deletion argument in §7 justifies this restriction. The path value is Cary's [D], Theorem 1, p. 57, restated in [T], Theorem 2, p. 5. Here is an independent proof of the needed lower bound. A representative on a path covers at most four edges via its neighbours. Since there are $4j+2$ edges, at least $j+1$ chosen classes are necessary. A source needs another colour. If $j+2$ colours suffice, exactly $j+1$ classes are chosen, and all remaining vertices form one independent class. This class has size at most $2j+2$ by pairing consecutive vertices. Thus at least $2j+1$ vertices lie in chosen classes, each of size at most two. At most one of these classes is a singleton. A pair can be seen by at most one vertex and a singleton by at most two, so there are at most $j+2$ nonsinks. But at least $2j+1$ tails are needed to cover the edges, impossible for $j\ge2$. For $j=1$ equality requires three tails each covering two different edges. Numbering the seven vertices from 0 to 6, the tails must be 1, 3 and 5. The two chosen classes must be a pair and a singleton among the four even sinks. The remaining class would contain all three tails and an adjacent sink, a contradiction.

Thus both ratios tend to $r$, simultaneously for all three choices. Negative values are impossible. This realises actual limits and covers both order growth in Problem 9 and degree growth in [D], pp. 59–60.

For $`D_H`$ direct the path **from $4j$ to $`0`$**. Every path vertex except $4j$ is the head of a sole outgoing arc on the path, and $4j$ is forced by the right leaves. The left hub must see a class within its leaves, and the right leaves are sources requiring a further colour. One colour per bundle suffices. In any orientation use individual path colours, one colour for all leaves pointing to hubs, and a different colour per hub for leaves receiving arcs. A hub either sees a path singleton, sees its own outgoing leaf class or is a sink. Therefore
```math
4j+3=c(D_H)\le M(G)\le4j+4.
```

**Prior cases · citations.** The exact high value is also [T], Lemma 14, p. 9, on a directed longest path including one leaf at each end. [D], pp. 59–60 and Observation 3, already gives the tournament example for underlying ratio 1 and discusses unbounded ratios on paths (whose degrees remain bounded).

### Relation to the excess · hand proof with definitions from [D]

The prose in [D], §6, p. 64, describes $Z_{\min}=m-\chi$, whereas equations (1)–(2), taking the varying cost to be $c$, give $Z_{\max}=M-\chi$ for $\varsigma^\star$. Substituting $m$ even inside the maximum would again give $Z_{\min}$. The two versions give the following comparison.
```math
\frac{m}{d}=\frac{\chi}{d}+\frac{Z_{\min}}d
\ \le\ \frac{c}{d}=\frac{\chi}{d}+\frac{c-\chi}{d}
\ \le\ \frac{\chi}{d}+\frac{Z_{\max}}d .
```
In particular boundedness of $Z_{\min}/d$ is equivalent to that of $m/d$, and boundedness of $Z_{\max}/d$ suffices for both questions. These are pointwise identities and inequalities, without interchanging sums and limsups.

On the trees above, $\chi=2$, so $Z_{\min}/d\to r$ and $Z_{\max}/d\to4r$. For $r>0$ even the same underlying sequence and both excesses allow different fixed ratios, $r$ and $4r$. The normalised maximum alone does not determine the minimum limit either. For comparison join vertices $p,q$, attach $t$ disjoint branches $p u_i v_i$ and put $t$ leaves at $q$. Then $\Delta=t+1$. Direct $u_i$ to both neighbours and $q$ to all its neighbours. Singleton $p,q$ and a bipartition of the rest suffice. Directing instead $v_i\to u_i$ forces $t$ singletons. For an arbitrary orientation give $p,q$ individual colours. For each branch give one singleton to $u_i$ if $v_i\to u_i$, otherwise to $v_i$. All unselected branch vertices are independent and can share a colour. If $p$ has an outgoing arc to some $u_i$, make one such $u_i$ singleton too if necessary. Divide the leaves at $q$ into two fresh colours by direction. This works since an outgoing arc of $u_i$ goes to a singleton and each nonsink hub sees a singleton or its outgoing leaf class. An extra singleton $u_i$ is needed only when $q\to p$. Then $q$ sees $p$ and its leaves need only one colour. If $p\to q$, $p$ sees $q$ and no extra singleton is needed. Hence $t\le M\le t+5$. For underlying degree the two normalised excesses tend to $0,1$, compared with $1/4,1$ above at $r=1/4$.

## 7. A recurrence for trees · a tool, hand proof

This section computes both costs on any tree in linear time. **That such algorithms exist is not new.** It follows from the work of Bagan, Boumediene Merouane, Haddad and Kheddouci, [*On some domination colorings of graphs*](https://doi.org/10.1016/j.dam.2017.06.013) (2017), by a Courcelle-type argument for graphs of bounded treewidth. We keep the explicit recurrence because the checks use it. It is an algorithm. It does not give the closed formulas for caterpillars that [T], §5, hopes for.

A caterpillar has a path such that every other vertex is a leaf attached to it. We give an explicit recurrence in the path order and leaf data. It computes the optimum, a colouring, and in the free case an attaining orientation. The same rule with a rooted traversal works on **every tree**.

### Reduction at a leaf

Deleting a leaf cannot increase the fixed cost. Restrict a colouring and discard an empty class if one disappears. A class that shrinks but stays nonempty still works wherever previously seen. Only the neighbour of the deleted leaf can lose a singleton witness. If that neighbour still needs one, split off any remaining out-neighbour as a singleton, spending at most the freed colour. Splitting a class preserves the witness condition for all who saw it. This proves the needed half of [T], Observation 1, p. 6, and also gives monotonicity for the free minimum by restricting an optimum orientation.

Conversely a leaf can be duplicated at its neighbour, with the same direction and colour, at no cost. Only that neighbour could have seen its class, and then it also sees the copy. For a specified spine we may therefore retain only one attached leaf per direction present at each vertex for $c$, or just one if any exist for $m$. In the free case duplicate the leaf of the retained optimum as often as needed. In particular the free answer depends only on **which** path vertices have attachments.

### Exact cost of a labelled tree

Use three roles for vertices and mark an arbitrary subset of the oriented edges.

* $S$ gets a singleton colour.
* $M$ must receive exactly one marked arc. Only these vertices can receive marks. All marked heads with the same tail form one group with its own colour.
* $R$ denotes the remaining vertices. Choose a budget $`b\in\{1,2\}`$. With $b=1$ forbid edges between two $R$ vertices. With $b=2$ use the two parts of the tree on the $R$ vertices.

Every nonsink must have an arc to $S$ or send at least one marked arc. The desired number is
```math
\min\bigl(\#S+\#\{\text{vertices sending marks}\}+b\bigr).\qquad\text{(4)}
```
Minimise over valid roles, marks and budgets, and over directions only for the free question.

Indeed, the indicated colours, disjoint across roles and groups, always work. Neighbours of any one vertex in a tree are independent. A vertex sending marks sees its whole group, and all other nonsinks see a singleton. Thus the charge is an upper bound even if the residual budget is partly unused.

Conversely start with an optimum colouring and choose one seen class per nonsink. Singleton chosen classes give $S$. A chosen class with two or more vertices can be seen by only one vertex. Two such witnesses and two members would be four distinct vertices on a four-cycle, since no vertex sees its own class. Mark all arcs from this unique witness to the class and give its members role $M$. Each nonsink chose only one class, so groups are neither joined nor charged twice. Everything else is $R$. A source guarantees at least one unchosen class, because no vertex sees a source and every oriented tree has one (§4). If there is one, use budget one, and otherwise two. This costs at most the original colouring. The two bounds prove (4), including the single vertex. Permitting a marked group of size one in the forward construction is harmless.

### Evaluating (4)

Root the tree and fix $b$. Process children before parents. A table entry for $v$ has key $(r,i,o,s,g)$, comprising its role and four bits indicating a received mark, an outgoing arc, an arc to $S$, and a sent mark. These refer only to edges processed so far. The cost includes all singleton charges in the processed part and all group charges except the one at $v$. Missing entries have infinite cost.

1. Initialise $(r,0,0,0,0)$ at $[r=S]$ for each role.
2. Fold each child $w$ into $v$. For every pair of finite entries reject an $R,R$ edge if $b=1$. Try the prescribed edge direction or both directions when free. Write $x\to y$ for the trial arc. Try $e=0,1$ for its mark. For $e=1$ require $r_y=M$ and $i_y=0$. Set
   ```math
   i_y\gets i_y\lor e,\quad o_x\gets1,\quad
   s_x\gets s_x\lor[r_y=S],\quad g_x\gets g_x\lor e .
   ```
   Other bits stay unchanged. Close $w$ by requiring
   ```math
   i_w=[r_w=M],\qquad \neg o_w\lor s_w\lor g_w .
   ```
   For the resulting key at $v$ take the minimum of the two input costs added together plus the updated $g_w$.
3. Close the root by the same test and add its $g$ and $b$. Take the least value over both budgets.

This is an induction on the folds. At initialisation there are no edges. The child edge is the only contact between the two processed parts. Its direction and mark account for all changes in their bits, and all incident edges of the child have now been read. Closure checks exactly its two remaining conditions and charges its group once. Conversely any labelling restricts to just such a pair of entries and edge choice. Future feasibility and cost depend only on the retained key, justifying the minimum. At the root no condition is pending.

There are at most $3\cdot2^4=48$ keys per budget and at most four edge choices per pair. Thus both time and space are linear in the number of vertices on a word RAM. Retaining a minimising predecessor for each entry at each fold recovers the arcs and roles, hence a colouring. On a caterpillar start at one end, fold the attached leaves at each position and the completed preceding position, and close at the other end. With multiplicities supplied as counts, the leaf reduction makes the value calculation linear in the number of spine positions (constant-time tests for zero). Listing all vertices still takes linear time in the full order.

**Example.** Take $0$ through $5$ in order and attach $6$ at $2$. Orient from $`\{0,2,4\}`$ to its complement. Take those three sources as $R$, put $1,6$ in $S$ and mark $4\to3,4\to5$. The four classes cost $2+1+1$. This is the triple family in §5 with core $2,3$ and one extra leaf, proving the free lower bound four. The bare $P_6$ costs three. With the same enlarged tree but $0\to1\to\cdots\to5$ and $2\to6$, the cost is six. The vertices $1,2,4,5$ are forced singletons and $2$ needs a class among $3,6$ disjoint from the source colour of $0$. Pairing $3,6$ works.

**Prior cases · citations.** [T], Lemmas 12–13, pp. 8–9, give the longest-path lower comparison and a $2m-1$ upper bound (the proof indexes $m$ path vertices). Lemma 14, p. 9, already gives the directed longest-path case, including six above. The lower comparison follows by leaf deletion. Use distinct path colours and give all off-path leaves the initial path vertex's colour. No such leaf touches that endpoint by maximality, and each nonsink on the path sees its successor singleton. Leaves sending arcs see internal singletons. [T], Lemmas 3–4, pp. 5–6, also treat in- and out-trees. Cary's [*A linear algorithm for minimum dominator colorings of orientations of paths*](https://pisrt.org/psr-press/journals/easl/05-vol-3-2020-issue-3/a-linear-algorithm-for-minimum-dominator-colorings-of-orientations-of-paths/), §2, Algorithm 1 and Theorem 2, treats prescribed paths. No path algorithm is used in (4), and neither is the false reversal theorem of §2.

## 8. Independent checks · exact computation outside Lean

[raw.py](raw.py) generates partitions in vertex order, inserting the next vertex into each existing nonconflicting block in turn or opening one new block. The order of first appearance removes colour permutations. A branch with at least the incumbent number of blocks cannot improve. At a leaf it tests, for every nonempty outgoing row, whether some nonempty block is a subset. No marking, covering, tree recurrence or cited value enters this solver. Free minima and maxima in small instances use both directions of each edge independently. A separate set-based predicate checks recovered colourings.

* [check.py](check.py) and [check.out](check.out) cover every labelled orientation through five vertices, disconnected ones included. At order five, 10,928 of 59,049 cost five. The fixed test was also checked on all loopless digraphs allowing opposite arcs through order four. The orientation runs compare the clique and completeness criteria and (1) against raw minima, enumerating subsets for both cover sizes. For each connected host every edge subset with connected nonempty support was considered on that support, plus single vertices. The fixed and independent maxima at orders four and five were $(1,1)$ and $(2,1)$.
* For orders one through eight, add a leaf in every possible place and deduplicate by the minimum over roots of the recursively sorted child encodings. This is complete by leaf deletion, and equal rooted codes give isomorphic rooted trees by induction. The 48 shapes (44 caterpillars) yielded 3,911 orientations before symmetry reduction within a shape. [tree.py](tree.py) agreed on all fixed values and free minima, including reconstructed solutions. Both leaf reductions were checked by raw search.
* [examples.py](examples.py) and [examples.out](examples.out) check both degree constructions by all orientations on selected trees through order 11, the tripartite examples through nine and the two-sided triple construction for path cores $k=1,2,3$ with $s=0,1,2$. The latter subgraphs were minimised by exhaustive orientation search. The two-colour hosts were checked in the displayed orientation and also exhaustively through order seven. Rim costs were minimised for lengths four through eight, wheel costs through rim length six, with the displayed fixed orientations checked throughout. The exceptional graph certificates were checked by subset search and direct colouring, including the six-cycle by exhaustive orientations. The other thirteen use one constructed orientation each, sufficient to test the upper bounds. The checks also cover all permitted attachment sets for a single five-cycle pendant.
* [extra.py](extra.py) and [extra.out](extra.out) check the worked example, the explicit five-cycle colouring, and the cited path and cycle minima and directed costs from orders four and three respectively through ten. They also certify the remaining complete bipartite and wheel host minima from the examples. For each, a fixed optimum gives an upper bound and all assignments from the next smaller palette fail properness, excluding every orientation at once. This covers the two wheel entries marked “untested” in the orientation loop of examples.out.
* [reversal.py](reversal.py) and [reversal.out](reversal.out) check §2, with [raw.py](raw.py) as the solver, on every orientation of one labelled copy of each tree shape through order seven.
* The tests establish only finite comparisons. The limits, the general tree algorithm and the universal discrepancies follow from the proofs above. See the [README](README.md) for commands and for the search and its limits.
