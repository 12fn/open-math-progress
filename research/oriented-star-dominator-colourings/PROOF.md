# Dominator colorings of oriented generalized stars

**Status.** The extrema below have paper proofs for all positive arm counts and lengths, under the convention that sinks are exempt from the domination requirement. Nothing is Lean-checked. The quotations transcribe the published PDF with the mathematics reset.

## Statements and convention · citation

Michael Cary, [*Dominator Chromatic numbers of orientations of trees*](https://pisrt.org/psrpress/j/odam/2021/1/dominator-chromatic-numbers-of-orientations-of-trees.pdf#page=6), *Open Journal of Discrete Applied Mathematics* 4(1) (2021), 4–11, [DOI](https://doi.org/10.30538/psrp-odam2021.0048). Both conjectures are on **printed p. 9**.

> **Conjecture 1.** The minimum dominator chromatic number over all orientations of the generalized star $GS_m^k$ is given by $\chi_d(GS_m^k)=3+m(\lfloor k/2\rfloor-1)$.

> **Conjecture 2.** The maximum dominator chromatic number over all orientations of the generalized star $GS_m^k$ is given by $m(k-1)+2$ and occurs when $GS_m^k$ is an (anti-)arborescence.

Section 4, p. 7, specifies $m$ paths of $k$ edges each, with just their initial vertex $o$ in common. Take $m,k\ge1$. Write $n=mk+1$ and number depths on each arm from 1 to $k$, with $o$ at depth 0. Proper means adjacent vertices differ in color. A color class consists of **all** vertices of a used color.

**Main convention. A sink has no obligation.** Each vertex $v$ with positive out-degree must have some nonempty color class entirely inside $`N^+(v)=\{u:v\to u\}`$. A sink may share a color. The construction in Lemma 11 (p. 8) shares a color among outer sinks for $k=2$, and the proof of Lemma 14 (p. 9) checks only positive out-degree vertices. Definition 1 (p. 5) literally quantifies over every vertex. We address this separately below.

## Correct extrema · hand theorem

Let $k=4q+r$, $`0\le r<4`$. Define $h$ by

| $r$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $h$ | $mq$ | $mq+1$ | $mq+1$ | $m(q+1)$ |

Under the main convention, in which sinks are exempt, over all orientations $D$,
```math
\boxed{\min_D\chi_d(D)=
\begin{cases}
h+1 & k=1\text{ or }(m,k)\in\{(1,2),(1,5)\},\\
h+2 & \text{otherwise},
\end{cases}
\qquad
\max_D\chi_d(D)=n-\max(0,m-2).}
```

In particular for $m\ge2$, $k\ge2$ the answers are $h+2$ and $m(k-1)+3$. The minimum on $GS_3^3$ is **5**, against 3 in Conjecture 1 and the upper bound of Lemma 11. Even a quick lower bound gives 4. The tail of the last edge of each arm must see a whole class confined to that arm away from the center. Those classes are distinct and the center needs another color. Paths already refute both conjectures. $GS_2^3$ is the path on seven vertices, where Cary's Theorem 2 (p. 5) gives 4 against 3 in Conjecture 1. The directed path on $2k+1$ vertices needs $2k+1$ colors (p. 5) against $2k$ in Conjecture 2 for $m=2$. For a discrepancy in the other direction, $GS_3^8$ has minimum 8 against the proposed 12. The maximum on $GS_3^2$ is **6**, against 5 in Conjecture 2.

## Minimum, upper bound · hand proof

Choose vertices $R$ at even depths so that every odd-depth vertex has a neighbor in $R$.

* If $r=0$ or $3$, use depths $2,6,10,\ldots$ through $k$ on each arm.
* If $r=1$ or $2$, use the center and depths $4,8,12,\ldots$ through $k$ on each arm.

There are $h$ selected vertices. The two odd depths next to each listed positive depth, together with depth 1 when the center is used, cover every odd depth in the indicated cases. Orient every edge from odd to even. Give each selected vertex a fresh singleton color, all odd vertices one further color and any remaining even vertices another. Each odd vertex sees a singleton and every even vertex is a sink. This uses at most $h+2$ colors.

When $k=1$ only two colors are needed. For a single arm of length 2, point both edges out of the middle and give the ends a common color. For a single arm of length 5 orient from odd to even and use the three classes $`\{1,3,5\},\{0,2\},\{4\}`$ in depth notation. Vertex 1 sees the pair and vertices 3 and 5 see 4.

## Minimum, counting the required classes · hand proof

Fix any orientation and valid coloring. Let $T$ be the vertices of positive out-degree. Each $v\in T$ chooses **one** class contained in its out-neighborhood. Write $t$ for the number of distinct chosen classes and $B$ for their union. A source (a vertex of in-degree zero) exists because the oriented tree is finite and acyclic. No chosen class can contain a source. There are at least $t+1$ colors.

Choose one representative of each chosen class, arbitrarily. Every edge has a tail in $T$, which is adjacent to its chosen representative. Consequently each edge has an endpoint adjacent to a representative. Say that the representative covers that edge. Index edge $i$ on an arm by its deeper depth $i$. A representative at positive depth $d$ covers only edges from $d-1$ through $d+2$ on its arm, clipped to $[1,k]$, and possibly first edges of other arms when $d=1$. The center covers just edges 1 and 2 where present.

We claim $t\ge h$. These lower bounds work for **every** choice of representatives.

* If $r=0$, edges $2,\ldots,k$ on each arm require at least $\lceil(4q-1)/4\rceil=q$ local representatives when the center is absent. With the center present, edges $3,\ldots,k$ still require $\lceil(4q-2)/4\rceil=q$ per arm.
* If $r=1$, the case $k=1$ follows from $T\ne\varnothing$. Otherwise with the center present, edges $3,\ldots,k$ need $q$ local representatives per arm. Without the center, edges $2,\ldots,k$ number $4q$ per arm. If there were only $mq$ representatives, every interval of four would have to fit wholly in these edges, with no overlap. The intervals would start at $2,6,\ldots,4q-2$ on each arm, forcing depths $3,7,\ldots,4q-1$. No representative would cover any first edge.
* If $r=2$, with the center present edges $3,\ldots,k$ need $q$ per arm. Without it edges $2,\ldots,k$ need $q+1$ per arm, giving $m(q+1)\ge mq+1$.
* If $r=3$, the $4q+1$ edges $3,\ldots,k$ need $q+1$ local representatives on each arm whether or not the center is present.

Thus $h+1$ colors are necessary, settling the exceptional upper bounds. It remains to exclude equality in all other cases.

## Minimum, excluding one leftover color · hand proof

Suppose exactly $h+1$ colors suffice. Then $t=h$, so all vertices outside $B$ have the same color. They are independent. Hence $B$ is a vertex cover, meaning it meets every edge. Also $T$ is a vertex cover because it contains every tail. Every vertex cover has size at least
```math
L=m\lfloor k/2\rfloor+\mathbf{1}_{k\text{ odd}}.
```
For even $k$, take the disjoint edges joining depths $(1,2),(3,4),\ldots$ on every arm. For odd $k$ take $(2,3),(4,5),\ldots$ on each arm and one edge from the center to depth 1. These matchings prove the bound.

For each chosen class $C$, let $T_C$ be its choosers. All arcs from $T_C$ to $C$ are present. The two sets are disjoint and nonempty. They cannot both have size at least two, since that gives a four-cycle. The arcs therefore form a star, possibly one edge, and
```math
|B|+|T|=\sum_C (|C|+|T_C|)\le 3h+\max(0,m-2).
```
Indeed, a star with at most two edges contributes at most 3. Every larger star must be centered at $o$, the only possible vertex of degree above two. Their arc sets are disjoint since each tail chooses only one class. If there are any such larger stars their total excess over 3 per star is at most $m-2$, by counting the incident edges at $o$.

We now compare $2L$ with this upper bound.

* For $m\ge2$ and $r=0,1,2$, the differences $2L-(3h+m-2)$ are respectively $m(q-1)+2$, $m(q-1)+1$, and $m(q+1)-1$. They are positive in all remaining cases.
* For $m=1$ and $r=0,1,2$, the differences $2L-3h$ are $q,q-1,q-1$ respectively. After removing the exceptions already settled, only $k=6$ needs attention. Equality there would force $B$ and $T$ each to be a three-vertex cover of the path on depths 0 through 6. The only such cover is $`\{1,3,5\}`$, since its complement must be four nonconsecutive depths. But then no member of $T$ has a neighbor in $B$.
* For $r=3$, every selection of $h$ representatives must put exactly $q+1$ on each arm and none at the center. Since representatives are arbitrary, no chosen class contains the center or meets two arms. Otherwise select the center, or switch the representative of a class between arms, contradicting these counts. Thus no star in the sum can have more than two edges, even at the center. Now $2L-3h=m(q-1)+2>0$ if $q\ge1$.
* For $k=3$ there is just one chosen class per arm. The center is outside $B$, so each depth-1 vertex belongs to $B$ to cover the first edge. The same class must meet the last edge. Its only possibility by properness is the pair at depths 1 and 3. Only depth 2 can see the pair. Neither the center nor any depth-1 vertex can see a chosen class, leaving the first edge without a possible tail.

All the remaining cases contradict equality. This completes the minimum proof.

## Maximum · hand proof

The value of the maximum also follows from Cary's Observation 1, Proposition 9 and Lemmas 3–4, as the [README](README.md) explains. Here is a direct proof.

For $m\ge2$ let $F$ consist of first vertices whose only in-neighbor is $o$. Every arm with first vertex outside $F$ contains a source of the whole orientation. Indeed, take a source of the path induced by the arm without $o$. It has no incoming edge within the arm. An incoming edge from $o$ would put it in $F$, contrary to the choice of arm.

Color all sources together, color $F$ together with a different color if nonempty, and give all remaining vertices individual colors. Both groups are independent and disjoint. A noncenter vertex of positive out-degree can point neither to a source nor to $F$, so sees a singleton. If $o$ has positive out-degree, it sees the entire class $F$ if present, and otherwise a singleton. The two groups together have at least $m$ vertices, so the coloring saves at least $m-2$ colors from $n$.

To attain the bound, direct one whole arm out from $o$ and all other arms toward $o$. Every nonsink has exactly one out-neighbor. Every vertex with an incoming edge must therefore be a singleton. The $m-1$ sources share one further color. The result is $n-(m-1)+1=n-m+2$. For $m=1$ a directed path forces $n-1$ singleton heads and one more color, reaching $n$.

**Which roots?** Cary's definition on p. 5 permits any root. In an in-tree, every nonsource is forced singleton and the sources can share. In an out-tree the nonempty out-neighborhoods are pairwise disjoint and partition the nonroot vertices. Each needs its own class, and the root needs another. Coloring each sibling group together attains this bound. Thus for $m\ge2$ rooting either way at a leaf gives $m-1$ nonroot leaves and achieves the maximum. A nonleaf root gives $m$ nonroot leaves and exactly $n-m+1=m(k-1)+2$. In particular, for $m\ge2$ the two orientations uniform about the center fall one short. With one arm the designated center is an endpoint, and both attain the maximum. The numerical claim in Conjecture 2 and the single-source or single-sink assertion of Lemma 10 (p. 8) fail. The existence of a maximizing (anti-)arborescence is true.

Maximizers need not have either form. On $GS_3^2$ take $o\to1\to2$, $o\leftarrow3\to4$, $6\to5\to o$. Vertices $1,2,o,5$ are forced singletons. The remaining vertices include the edge $3\to4$ and need two more colors. Six suffice by the bound. Both 3 and 6 are sources, and both 2 and 4 are sinks.

## Other readings · hand proof

**Literal open out-neighborhood, every vertex.** Every orientation has a sink, for example the end of a longest directed path. Its empty out-neighborhood contains no nonempty class. There are no valid colorings. Both extrema are undefined (both infinite if infeasibility is assigned $+\infty$). Neither finite conjecture holds under this wording. There is no finite numerical counterexample within a class of feasible orientations on that reading.

Two possible repairs also leave both proposed formulas false.

* **Only sinks may count themselves**, so each sink must be singleton and other vertices still need an open witness. The last-edge bound of 4 on $GS_3^3$ still holds. The one-outward-arm construction on $GS_3^2$ still forces and admits 6 colors because the sink is already a singleton.
* **Every vertex may use its closed out-neighborhood** $`N^+[v]=N^+(v)\cup\{v\}`$. A last-edge tail on $GS_3^3$ still needs a class confined to its own arm, even when the class is its own singleton. For the maximum take $GS_3^6$. Partition the six noncentral vertices on each arm into two consecutive triples. In each triple choose the tail of one internal arc. Give the six chosen vertices at most two colors by depth parity, all 13 others distinct fresh colors. Each chosen vertex sees the singleton head of its arc and every other vertex sees itself. Thus every orientation admits such a coloring with at most 15 colors, below the proposed 17.

Only the main convention is used for the exact extrema above.

## Independent small cases · exact computation

[stars.py](stars.py) tests all positive $(m,k)$ with $mk\le9$. It builds set partitions in vertex order, trying every existing block except the parent's and then one new block. This lists all proper colorings up to renaming. For each orientation bit mask it checks block containment in each nonempty out-neighborhood and stops at the first passing partition in order of color count. It also checks that every orientation has a sink. The formulas are used only to compare the resulting extrema. [stars.txt](stars.txt) gives $m,k$, number of proper partitions, pairs (color count, number of orientations), and a maximizing mask with multiple sources and sinks when one exists. On $GS_3^3$ the counts at 5 through 9 colors were 34, 181, 202, 83 and 12. The hand proof does not depend on these tests.
