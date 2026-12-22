# Goodness for a fixed clique size in ordered graphs

**Status.** A partial positive answer to a question of Marian Poljak, for each fixed clique size $`n`$. It covers noncrossing graphs, graphs in which each edge is crossed at most once, all connected ordered graphs with at most ten vertices, and graphs built from such pieces. The general question stays open. Nothing here is checked in Lean and no human expert has reviewed it. The computations for nine and ten vertices are the AI referee's and are marked below.

## Question and conventions (citation)

Marian Poljak, [*Computing and estimating ordered Ramsey numbers*](https://dspace.cuni.cz/bitstream/handle/20.500.11956/119412/130285233.pdf?isAllowed=y&sequence=1#page=32), Charles University bachelor's thesis (2020), Problem 3.24, printed page 28, asks

> Does it hold that a connected ordered graph is $`n`$-good if and only if each of its connected ordered subgraphs is $`n`$-good?

Poljak was encouraged to ask it by a characterization of monotone caterpillars and by computations through six vertices, and expresses doubt about a positive answer just below the question. Conjecture 3.21 concerns goodness for **all** clique sizes simultaneously. Martin Balko and Marian Poljak, [*On off-diagonal ordered Ramsey numbers of nested matchings*](https://arxiv.org/abs/2201.07637), repeat the question after their Conjecture 17 and report that no graph with at most six vertices is 4-good except the monotone caterpillars. With their Proposition 14 this already answers the question for $`n\ge4`$ through six vertices.

Throughout, “good” refers to one fixed $`n`$. In the cited papers the word alone often means good for every $`n`$.

Following Definitions 1.8–1.10 and 3.2 and Section 3.2 of the thesis, the vertices of $`F`$ are $`[k]=\{1,\ldots,k\}`$ in increasing order. A copy is an increasing injection preserving every edge. Extra edges are allowed. Write $`R(F,n)`$ for the smallest order forcing a red copy of $`F`$ or a blue $`K_n`$ in every red-blue colouring of the ordered complete graph. Write pairs of labels side by side for edges, so $`1k`$ denotes the edge from the first to the last vertex. For a nonempty connected graph, $`n`$-goodness means

```math
R(F,n)=(k-1)(n-1)+1.
```

The reverse implication in the question includes $`F`$ itself. Requiring only **proper** subgraphs would change the answer, as the triangle and its proper connected subgraphs show at $`n=3`$.

## First result (hand proof)

For $`n\ge3`$, a connected **noncrossing** ordered graph is $`n`$-good exactly when it is a monotone caterpillar, meaning a succession of one-sided stars joined last vertex to first vertex. Allow a singleton. Thus the question has a positive answer here. The proof also works whenever every nonsingleton final piece has an edge joining its ends, even if some edges cross.

### Elementary reductions

A singleton or $`n=1`$ gives Ramsey number one. For $`n=2`$ the Ramsey number is $`k`$. Otherwise $`n-1`$ separate red cliques of size $`k-1`$, with every edge between them blue, give the lower bound by connectivity. A colouring at the claimed threshold avoiding both alternatives proves failure. Such a colouring for $`n=3`$ suffices for every larger $`n`$. Append $`n-3`$ separate red cliques of size $`k-1`$, with all new external edges blue. Each gives a blue clique at most one extra vertex and cannot house $`F`$. This is Poljak's Proposition 3.13, that good at $`n+1`$ implies good at $`n`$, applied repeatedly.

A one-sided star has its centre first or last. For the first case, in the absence of a red star each vertex has at most $`k-2`$ later red neighbours. Take the first remaining vertex and discard it and these neighbours, repeating until no vertices remain. The selected vertices form a blue clique, with at least $`n`$ selections from $`(k-1)(n-1)+1`$ vertices. Reverse the order for the other case. Reversing both host and target preserves the copy relation. This also follows from Poljak's Corollary 3.18.

At an interior vertex $`v`$ with no edge $`xy`$ satisfying $`x<v<y`$, split into the induced prefix $`P`$ ending there and suffix $`S`$ starting there. Both are connected since a simple path to $`v`$ stays on its starting side. By [Gishboliner, Kravtsov and Li, Lemma 2.1(2)](https://arxiv.org/pdf/2610.28299v1#page=7),

```math
R(F,n)-1=(R(P,n)-1)+(R(S,n)-1).
```

Indeed, concatenate avoiding colourings of orders $`R(P,n)-1`$ and $`R(S,n)-1`$ and make every edge between them red. No blue clique of order $`n`$ results. The image of $`v`$ would force the whole prefix into the first part or the whole suffix into the second. Conversely, with one more vertex and no blue $`K_n`$, at most $`R(P,n)-1`$ vertices fail to end a red prefix copy, since their set contains no such copy. At most $`R(S,n)-1`$ fail to start a red suffix copy. Some vertex serves both roles and the absence of straddling edges lets the copies combine. Since $`k-1=(|P|-1)+(|S|-1)`$, the nonnegative excesses over the lower bounds add. Thus goodness is equivalent to goodness in both pieces. Repeat to exhaustion.

### The end-edge lemma

Suppose $`1k`$ is an edge of $`F`$. Only one-sided stars can be $`3`$-good. Suppose the graph is not a one-sided star. We construct an avoiding colouring on $`2k-1`$ vertices. We may take $`k\ge3`$.

**Neither endpoint is a leaf.** Choose edges $`ik,1j`$ with $`1<i,j<k`$, allowing $`i=j`$. Order the host as $`L<z<R`$, where each side is a red clique of size $`k-1`$. Let $`d`$ be number $`i`$ in $`L`$ and $`e`$ number $`j-1`$ in $`R`$, counting from one. Make $`de`$ the only red edge across the two cliques. The only blue edges at $`z`$ are $`zd,ze`$. A blue triangle would need $`z,d,e`$, which fails on $`de`$.

A copy on one side with $`z`$ must use all those vertices and would miss $`ik`$ on the left or $`1j`$ on the right. A copy using both sides must start at $`d`$ and finish at $`e`$. Vertex $`j`$ must lie in $`L`$, since its image must be a red neighbour of $`d`$ strictly before $`e`$. Likewise $`i`$ must lie in $`R`$. The available suffix of $`L`$ and prefix of $`R`$ give

```math
j\le k-i,\qquad k-i+1\le j-1,
```

a contradiction.

**A leaf endpoint.** Reverse if needed to make $`1`$ a leaf. Unless the graph is a star centred at $`k`$, there is an interior $`t`$ whose neighbourhood differs from $`\{k\}`$. Adapt the five-cycle construction of [Gishboliner, Kravtsov and Li, Lemma 6.3](https://arxiv.org/pdf/2610.28299v1#page=26). Let $`A,D,E`$ be singletons and $`B,C`$ red cliques of size $`k-2`$. Make the red interclass pairs exactly $`AB,AC,BD,CE,DE`$, complete between the indicated classes. Their complement on classes is a five-cycle and hence there is no blue triangle. Split $`C`$ into $`C_1,C_2`$ with $`|C_1|=t-1`$ and order the host

```math
A<B<C_1<D<C_2<E.
```

The edge $`1k`$ must enclose at least $`k`$ positions counting its endpoints. Even including the intervening $`D`$, the span of the whole of $`C`$ covers only $`k-1`$ positions. Likewise $`A,B`$ cover $`k-1`$ and $`D`$ through $`E`$ cover $`2+|C_2|=k-t+1<k`$. This leaves three possibilities.

* From $`A`$ to $`C`$, the connected graph remaining after deletion of leaf $`1`$ ends in $`C`$ and has no access to $`A,E`$. There are no red edges from $`C`$ to $`B,D`$, leaving only $`k-2`$ places for $`k-1`$ vertices.
* From $`B`$ to $`D`$, connectedness excludes $`C`$. The other two classes together have only $`k-1`$ positions.
* From $`C`$ to $`E`$, every vertex of $`C,D,E`$ is forced. Vertex $`t`$ lands on $`D`$, which has only $`E`$ as a red neighbour in this set. Connectedness forces the neighbourhood of $`t`$ in $`F`$ to equal $`\{k\}`$, a contradiction.

### Passing to connected subgraphs

A crossing consists of edges $`ac,bd`$ with $`a<b<c<d`$. In a noncrossing final piece with at least two vertices, the last neighbour $`r`$ of the first vertex must be the last vertex. Otherwise any edge strictly straddling $`r`$ would cross the edge to $`r`$, since it cannot start at the first vertex. Thus $`r`$ would be a split. The lemma and additivity prove the stated characterization (the positive direction is also Poljak's Corollary 3.20).

In a split, a connected subgraph either stays on one side or, if it uses vertices strictly on both sides, contains the common vertex. Its restrictions in the latter case are connected by the same simple-path argument and meet in a split of the subgraph. Induct on the number of pieces. At a one-sided star every connected subgraph is a singleton or a one-sided star. Additivity now proves the assertion.

## Crossing pieces (hand proof except where marked)

The following extends the first result. Split a connected ordered graph to exhaustion. Suppose **each** resulting piece satisfies at least one of the following.

1. It has at most ten vertices.
2. It has an edge between its ends.
3. Each of its edges is crossed by at most one other edge.

Then Problem 3.24 has a positive answer for the graph, for every $`n`$. More precisely, for $`n\ge4`$ all pieces must be one-sided stars for goodness. For $`n=3`$ one may also use the following crossing double-stars. Within these three conditions, the ones that occur have order at most ten. The allowed pieces suffice in both statements. Singletons are understood separately.

Use [Gishboliner, Kravtsov and Li, Definition 6.1](https://arxiv.org/pdf/2610.28299v1#page=25). Write $`D(a,b)`$ for the tree on $`A<\ell<r<B`$ with $`|A|=a, |B|=b`$, edge $`\ell r`$, all edges from $`A`$ to $`r`$ and all from $`\ell`$ to $`B`$. Here both parameters are positive. Each edge from $`A`$ to $`r`$ crosses all $`b`$ edges from $`\ell`$ to $`B`$, and conversely. Thus the only such tree satisfying condition 3 is $`D(1,1)`$, the path with edges $`13,23,24`$. Figure 3.4 of Poljak's thesis already records that this graph is 3-good and not 4-good.

### The order of the two neighbourhoods

Work in a connected piece of order at least two with no split and no edge $`1k`$. Choose **any** edges $`1r,sk`$. We show that $`3`$-goodness requires $`s<r`$. For all the following five-cycle hosts the classes are red cliques. Consecutive classes on the specified cycle are completely red to one another. Other pairs are blue, so no blue triangle exists. Several separated blocks may have the same class. The counts always total $`2k-1`$.

Suppose $`r\le s`$. Use the red cycle $`A,D,B,Z,C,A`$, in the following linear order with block sizes as exponents.

```math
 A^{r-1}\ B^{s-1}\ Z^1\ C^{k-r}\ D^{k-s}.
```

In a proposed copy, use vertex numbers for their images. Neither $`r`$ nor $`s`$ can be in $`D`$, by the number of positions still required including that vertex.

* If $`1`$ is in $`A`$, then $`r`$ must be in $`C`$. Hence $`s`$ and then $`k`$ are in $`C`$, which cannot hold all of $`r,\ldots,k`$.
* If $`1`$ is in $`B`$, then $`r`$ is in $`B`$ or $`Z`$, and $`s`$ is in $`Z`$ or $`C`$ by the size of $`B`$. Hence $`k`$ is in $`C`$. There is no red edge between $`B`$ and $`C`$. Connectivity forces the use of $`Z`$ and its preimage would be a split.
* Starting at or after $`Z`$ leaves no red connection to $`D`$ from $`Z,C`$. Neither $`Z,C`$ together nor $`D`$ alone has enough vertices.

This proves the restriction. In particular, in any remaining candidate every edge at the first vertex crosses every edge at the last.

### Two connected intervals

Now suppose $`1<s<r<k`$, $`s>2`$ and both $`[2,s]`$ and $`[2,r]`$ induce connected graphs. This too prevents $`3`$-goodness. Use the cycle on digits $`0,1,2,3,4,0`$ in the order

```math
 X\ A\ B\ Y\ C\ D
 \quad=\quad 0^1\ 4^{r-2}\ 1^{s-1}\ 3^1\ 2^{k-s}\ 4^{k-r}.
```

Vertex $`r`$ cannot be in $`D`$ by capacity.

* From $`1`$ in $`X`$, the edge $`1r`$ forces $`r`$ into $`B`$. The connected interval $`[2,r]`$ must lie entirely in $`B`$, since $`A,B`$ are blue to each other. This needs $`r-1>s-1`$ positions.
* From $`1`$ in $`A`$, vertex $`r`$ must be $`Y`$. The connected interval $`[2,r]`$ cannot use $`B`$, which has no red link to $`A,Y`$. Now $`1,\ldots,r-1`$ do not fit in $`A`$.
* From $`1`$ in $`B`$, vertex $`r`$ must be in $`C`$. Vertex $`s`$ is at or after $`Y`$. In $`C`$ it would force $`k`$ there as well, needing $`k-s+1`$ positions. At $`Y`$ it has no red connection to $`2,\ldots,s-1`$ in $`B`$, contrary to connectivity of $`[2,s]`$.
* From $`1`$ at or after $`Y`$, vertex $`s`$ must be in $`C`$ or $`D`$ and $`k`$ in that same block, again impossible.

The reflected condition gives the same exclusion.

### The two extreme leaves

Suppose the only neighbours of $`1,k`$ are respectively $`r=k-1`$ and $`s=2`$. Then $`M=F[2,k-1]`$ is connected by leaf deletion. For $`k\ge5`$ we prove failure at three.

Let $`t`$ be the largest index in the component of $`2`$ in $`M-r`$. If $`t\ge4`$, put $`p=t-1`$, so $`3\le p\le k-3`$. There is a path from $`2`$ to $`t`$ within $`[2,t]`$. Use the same cycle on digits with block order

```math
 X\ B\ A\ D\ C
 \quad=\quad 0^1\ 1^p\ 4^{k-3}\ 3^2\ 2^{k-1-p}.
```

* From $`1`$ in $`X`$, vertex $`r`$ must be in $`B`$ or $`A`$. The connected $`M`$ would be wholly in one of those blocks, each too small.
* From $`1`$ in $`B`$, vertex $`r`$ and hence $`k`$ are in $`C`$. Since $`D,C`$ together have at most $`k-2`$ positions and the edge from $`2`$ to $`k`$ is required, vertex $`2`$ must be in $`B`$. Vertex $`t`$ is beyond $`B`$ but before $`C`$, since $`k-t+1=k-p>|C|`$. This contradicts the path in $`[2,t]`$, as $`B`$ has no red edge to $`A,D`$.
* From $`1`$ in $`A`$, the last vertex must be in $`C`$ since $`|A|+|D|=k-1`$. Vertex $`2`$ must be in $`A`$ by the size of $`D,C`$, contradicting the edge from $`2`$ to $`k`$. A later start lacks space.

Reverse the argument if the component of $`r`$ in $`M-2`$ reaches any vertex at or before $`k-3`$. Otherwise the two components lie in $`\{2,3\}`$ and $`\{k-2,k-1\}`$ respectively. They cover $`M`$, since a shortest path from any vertex to the nearer of $`2,r`$ avoids the other endpoint. Thus $`k\le6`$.

**Exact computation for the last small cases.** At five, $`M`$ contains a spanning tree with edge set $`\{23,24\}`$ or $`\{23,34\}`$ up to reversal. At six, $`3`$ must be adjacent to $`2`$ and $`4`$ to $`5`$, and the only possible link between the two pairs is $`25`$ by the component restrictions. Adding the two leaf edges in each case, the respective avoiding words on the same five-cycle are `011442234` for both five-vertex trees and `01114422334` for six. Function `base_cases` in `verify.cpp` checks all increasing subsets in these words. Extra edges cannot restore an embedding. At four the connected middle forces exactly $`D(1,1)`$.

### Why one crossing per edge suffices

**Lemma.** Let a connected piece of order at least two have no split and no edge $`1k`$, and suppose it has edges $`1r`$ and $`sk`$ that are crossed by no edges except possibly each other. If it is 3-good, it is $`D(1,1)`$.

After the first exclusions we have $`1<s<r<k`$. Neither $`1r`$ nor $`sk`$ has another crossing, by assumption. Both endpoints are leaves since all pairs of edges from opposite ends cross. Vertices strictly between $`1`$ and $`s`$ cannot link past $`s`$ without crossing $`sk`$, and cannot link to $`1`$. So $`[2,s]`$ is connected. Also $`[2,r]`$ is connected. Indeed, after deleting the two leaves, any edge from strictly before $`r`$ to strictly after it would cross $`1r`$. Thus simple paths to $`r`$ stay in the interval. The two-interval exclusion forces $`s=2`$, and reversal forces $`r=k-1`$. The extreme-leaf argument finishes the proof of the lemma. Arbitrary other crossings away from the two specified edges are allowed. Under condition 3 any choice of the two edges satisfies the assumption, because they cross each other.

### Small pieces without any crossing restriction

**Hand reduction.** For a piece still under consideration take $`r=\min N_F(1)`$ and $`s=\max N_F(k)`$, with $`1<s<r<k`$. Extend the two edges $`1r,sk`$ to a spanning tree by repeatedly joining components. Their presence keeps the same extremal neighbours and prevents every split. The tree must itself be $`n`$-good if $`F`$ is, by containment and the identical connected lower bound at the same order.

**Exact computation.** For $`4\le k\le10`$ every such tree other than a crossing double-star fails at three, and every crossing double-star is $`3`$-good. The counts for orders four to eight are from `verify.cpp`. **Orders nine and ten were done by the AI referee.** The referee found the colourings and checked them with two of the referee's own programs, [audit/trees.cpp](audit/trees.cpp) and [audit/recheck.cpp](audit/recheck.cpp), which enumerate the trees and test copies in different ways. The exclusions count trees after imposing the endpoint conditions and removing the double-stars.

| Order | Labelled trees scanned | Exclusions | Double-stars | Avoiding hosts supplied |
|---:|---:|---:|---:|---:|
| 4 | 16 | 0 | 1 | 0 |
| 5 | 125 | 11 | 2 | 9 |
| 6 | 1,296 | 167 | 3 | 62 |
| 7 | 16,807 | 2,516 | 4 | 285 |
| 8 | 262,144 | 42,870 | 5 | 1,229 |
| 9 (referee) | 4,782,969 | 831,482 | 6 | 399 |
| 10 (referee) | 100,000,000 | 18,187,085 | 7 | 877 |

That the double-stars of orders nine and ten are $`3`$-good was shown by the referee with the solver Z3 ([audit/ds.py](audit/ds.py)), without an independently checked certificate. Through order eight the exhaustive search in `verify.cpp` shows it without a solver.

**Hand deduction.** If the spanning tree is a crossing double-star then $`r=s+1`$ and the two end edges determine the entire tree, namely $`D(s-1,k-r)`$. An extra edge in $`F`$ could be retained along with the two disjoint end edges in another spanning tree, since these three edges cannot form a cycle. This contradicts uniqueness. For $`n\ge4`$, [Gishboliner, Kravtsov and Li, Lemma 6.4](https://arxiv.org/pdf/2610.28299v1#page=27) rules out every proper crossing double-star at four, and Proposition 3.13 of the thesis, applied repeatedly, propagates the failure. Through order eight, explicit colourings are in [audit/ds4_hosts.txt](audit/ds4_hosts.txt) and are checked by [audit/check_ds4.py](audit/check_ds4.py), so the lemma is not needed there. **For orders nine and ten the statement for $`n\ge4`$ relies on Lemma 6.4.** (The file also has colourings for $`D(1,6)`$ and $`D(2,5)`$ of order nine.)

Every connected subgraph of $`D(a,b)`$ containing both centres must include their edge and is a smaller or equal double-star, allowing a side to become empty and give a one-sided star. With at most one centre it is a one-sided star or a singleton. The finite positive checks therefore give inheritance at three for these pieces. Combining the cases by the split argument proves the extended result.

## What remains

A counterexample can be restricted to an unsplit good piece containing a bad connected subgraph, by the same split argument. Such a piece would have at least eleven vertices, no end edge, and $`s=\max N_F(k)<\min N_F(1)=r`$. At least one of $`1r,sk`$ has an additional crossing, by the lemma above. (Without the referee's computations for nine and ten vertices, the bound is nine.) If $`s>2`$, at least one of $`[2,s],[2,r]`$ must be disconnected, with the corresponding reflected restriction at the other end. These are necessary conditions only.

For example, the nine-vertex tree with edges $`15,25,26,35,45,47,48,49`$ satisfies these structural tests, though not the bound on the order. It contains the bad five-vertex tree on $`1,2,4,5,6`$ with standardized edges $`14,24,25,34`$ (covered by the finite exclusions). The two-interval argument cannot force $`[2,4]`$ into a single block because that interval is independent. This shows a limit of the two-interval argument only. The tree itself is not 3-good: the five-cycle word `01122343444111410`, found by the referee, avoids it.

To extend the classification by the same method would require avoiding colourings for the remaining non-double-star trees in unbounded orders, or an analysis of any good exceptions and their subgraphs. For the double-stars at three one also needs downward closure in the two parameters beyond the checked range. The asymptotic part of [Gishboliner, Kravtsov and Li, Theorems 1.5 and 1.7](https://arxiv.org/pdf/2610.28299v1#page=3) cannot infer failure at a particular small clique size from superlinear growth. No general answer is claimed.

## How to check the computations

These are exact finite checks outside Lean. No floating point or probabilistic step is used. The programs in this directory use no external solver, and all search branches in the verifier are exhaustive. Run `sh check.sh`, with Python 3.10 or later and GNU C++17. `sh check.sh all` adds the referee's verification for nine and ten vertices. For ten vertices it goes through all $`10^8`$ trees, which took about two minutes and one gigabyte of memory on one processor core. It uses the 399 and 877 colourings in [audit/hosts_k9.txt](audit/hosts_k9.txt) and [audit/hosts_k10.txt](audit/hosts_k10.txt), one word per line on the five-cycle.

The expected transcripts are [check.out](check.out), [stress.out](stress.out), [verify.out](verify.out) and [audit/recheck.out](audit/recheck.out).

* [check.py](check.py) generates all edge subsets through order four, retains connected graphs, and tests both clique sizes three and four directly at the threshold. Each increasing target subset gives a clause requiring some target edge blue. Each clique subset gives a clause requiring some edge red. A branch fails on an empty unfulfilled clause, propagates the unique remaining edge of any unit clause, and otherwise branches on both colours of an unassigned edge. Once all clauses hold, any completion works. This tests goodness by the connected lower bound. For each good target it checks all connected subgraphs including edge deletions. It independently tests generation by joins of stars and the end-edge characterization. Of 38 connected graphs on four vertices, 23 are noncrossing, seven of those good at each size. Only $`D(1,1)`$ adds a good crossing graph at three. Through four vertices there are 44 connected targets and 88 target-size pairs.
* [stress.py](stress.py) tests the three general crossing constructions in order of appearance on every applicable unsplit tree without the end edge through order seven. It tests all choices of end neighbours for the first two. It checks blue triples and all increasing subsets. These tests support the hand proofs only.
* [verify.cpp](verify.cpp) enumerates labelled trees via every Prüfer word of length $`k-2`$ (standard Prüfer bijection, decoding by removing the least current leaf). For coverage, repeatedly delete the least leaf of any given tree and record its neighbour until only two vertices remain. Each vertex occurs in the remaining word its current degree minus one times, since every incident edge except its final one is deleted with the other endpoint. Thus decoding always identifies the same least leaf and reconstructs the tree. The program retains precisely the trees without the end edge satisfying the strict endpoint restriction. For the negative checks, [hosts5](hosts5), [hosts6](hosts6), [hosts7](hosts7) and [hosts8](hosts8) contain one colouring per line, on $`2k-1`$ vertices. Pairs are in lexicographic order with `1` blue and `0` red. Each host is checked for blue triangles. For each target edge the verifier stores the set of increasing $`k`$-subsets on which that edge is blue. A host excludes the target exactly when the union over all target edges covers all subsets. Each excluded tree must find such a host. At four there are no negative cases after the filters.
* For each double-star up to reversal, `positive` in the verifier constructs the same two types of clauses as the Python test, using increasing subsets generated by bit masks. The recursive function `avoidable` returns false at every root. There is no search cutoff in the verifier. The recorded node counts are for reproducibility. The search itself can be replayed without trusting a solver verdict.
* [generate.cpp](generate.cpp) is optional provenance for the host files. It searches first among five-cycle colourings, then by bounded branching, also trying reversed colourings. Its cutoff can only miss a witness. All witnesses and coverage are independently checked by `verify.cpp`. To regenerate a file, compile with `g++ -std=c++17 -O2 generate.cpp -o generate`, then run e.g. `./generate 5 > regenerated5`. Use orders five through eight only.
