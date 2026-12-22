# Effective stumps from runs, paths and matchings

## 1. Model and results

Write $X=[m]$, $m\ge2$, and let $P,N$ partition $X$ into the two true classes. Each of $d\ge1$ orders offers both prediction polarities at each internal gap between different labels. There are no constants. The output is the family of distinct inclusion-minimal mistake sets in the union. Any orders constructed below give strict real features by taking each point's position as its coordinate. They may be repeated.

Our main results are as follows.

1. For any prescribed nonempty antichain we compute the least number of features giving exactly that output, or infinity. The computation uses reachability and one ordinary maximum matching. A structural recurrence over subsets then gives $Q_T(m,d)$ for every $m,d$. It has no feature-order enumeration. The outer optimization can be large.
2. For $m=2n+1$, $|P|=n$, the minimum number of features giving every $n$-set except $P$ is
$$
D_n=\tfrac12\binom n{\lfloor n/2\rfloor}\binom{n+1}{\lceil n/2\rceil}=B_n.
$$
Here $D_n$ is this minimum and $B_n$ is half the size of the largest group of these $n$-sets having the same number of positive members. One feature gives at most two sets of a group, so $D_n\ge B_n$.

We also obtain a sharp formula at **every** budget for the largest number of surviving $n$-sets with these labels.

3. For $m=2n$ the unrestricted ceiling is $\binom{2n}{n-1}$ and the exact feature threshold is given in §9. For both parities we characterize equality at the ceiling and at the transition bound. Section 11 gives a further exact odd range, including examples where survivors on several levels are necessary to beat the balanced middle-level count.

The problem and prior partial results are described in [README.md](README.md) and [PRIOR_WORK.md](PRIOR_WORK.md). We include the combinatorial arguments below, using the standard matching theorems of Hall and Tutte.

## 2. From transitions to a directed graph

Assume both classes nonempty. Use $C$ for either class, $\bar C=X\setminus C$. A transition with left-side set $S$ ending in class $C$ and right side beginning in $\bar C$ has a good polarity predicting $C$ on $S$. Its error is
$$
e(S,C)=S\triangle C .
$$
The other polarity is always strictly dominated on the feature. If a previous transition exists, the good polarity there predicts $\bar C$ on the left, just as the bad polarity does here, and corrects the entire intervening nonempty run of class $C$ with no other change. If only a next transition exists, its good polarity similarly corrects the intervening run of $\bar C$. With only one transition the good error is empty. Consequently only good errors matter, even across features. This is the transition reduction of [Kudriashov, §3](https://rstation.ai/problems/machine_learning/papers/3). Each good error misses a member of each class, namely the points flanking its gap. Put
$$
\mathcal E=\{E\subseteq X:P\nsubseteq E,\ N\nsubseteq E\}.
$$
In particular there are at most $d(m-1)$ survivors.

Given any allowed family $L\subseteq\mathcal E$, build the following graph $G_L$. Its inner vertices are
$$
v=(S,C)=(E\triangle C,C),\qquad E\in L,\quad C\in\{P,N\}.
$$
Here $S$ contains a member of $C$ and $X\setminus S$ contains a member of $\bar C$. Denote the two vertices of one $E$ by $v$ and $v^*=(X\setminus S,\bar C)$. Include a source $s$ and sink $z$. The complete arc rules are

* $s\to(S,C)$ when $S\subseteq C$,
* $(S,C)\to(T,\bar C)$ when $S\subsetneq T$ and $T\setminus S\subseteq\bar C$,
* $(S,C)\to z$ when $X\setminus S\subseteq\bar C$.

Prefix size strictly increases. Reversal $*$ exchanges $s,z$ and reverses every arc. The graph has at most $2^{m+1}+2$ vertices. Its inner arcs can be listed by class and by assigning each point to the prefix, the new run or the remainder, at most $2\cdot3^m$ trials.

**Path correspondence.** The $s$–$z$ paths encode exactly the features with all good errors in $L$, up to ordering each monochromatic run internally. Indeed the transitions of a feature give such a path. Conversely the first prefix, successive differences and terminal remainder are nonempty monochromatic blocks, alternating in class by the arc rules. Listing each in any order makes precisely the indicated transitions. In particular no unstated transition is introduced by filling a gap.

## 3. Minimum number of features

Let $F\subseteq L$ be nonempty. We require every member of $F$ to occur as a good error and permit all good errors in $L$. Call the minimum feature count $h(F,L)$, with value $\infty$ for impossibility. If any member of $F$ has neither vertex on an $s$–$z$ path, set $h=\infty$. Otherwise both its vertices lie on such paths by reversal.

Make an undirected graph $H$ on the $2|F|$ vertices of the required errors. For vertices $u,v$ of **different** errors put
$$
\{u,v\}\in H \quad\Longleftrightarrow\quad u\leadsto v^*\text{ in }G_L .
$$
Reachability here uses the entire allowed graph and is symmetric in the two arguments by reversal. Let $\nu(H)$ be the maximum number of edges with no shared vertex.

**Matching theorem.** In the feasible case,
$$
h(F,L)=|F|-\nu(H).
$$

For the lower bound, from any cover assign each required error to just one occurrence. On each feature take the assigned vertices in path order. Consecutive assigned vertices $a,b$ give the edge $\{a,b^*\}$. All these edges form a matching, since an interior assignment uses different vertices for its preceding and following links and each error was assigned just once. If $r$ features receive assignments this produces $|F|-r$ edges. Thus at least $|F|-\nu(H)$ features are needed.

For the construction, take a maximum matching. Add a distinguished edge between the two vertices of each error. Every vertex has one distinguished edge and at most one matching edge. A cycle would alternate between the two types. Traverse it, recording the vertices $a_1,\ldots,a_k$ just before taking a matching edge. The matching edges then have form $\{a_i,a_{i+1}^*\}$ with cyclic indices. They imply $a_i\leadsto a_{i+1}$, impossible by strict prefix growth. So every component is a path beginning and ending with a distinguished edge, including the possible single-edge paths. There are $2|F|-(|F|+\nu(H))$ components.

Traverse each path and record the vertices just **after** traversing each distinguished edge. Each recorded vertex reaches the next by the same edge rule. Prepend a path from $s$ to the first and append a path from the last to $z$, possible by the feasibility check. Concatenation gives a directed path by acyclicity. Extra occurrences along the connecting paths are allowed, even if another component already covers them. The path correspondence now constructs the required features. This proves both directions.

The inner computation is polynomial in $2^m$ by ordinary graph reachability and general graph matching. Even without a matching algorithm one may use the recurrence $\nu(\varnothing)=0$ and, for any vertex $u$,
$$
\nu(H)=\max\big(\{\nu(H-u)\}\cup
 \{1+\nu(H-\{u,v\}):v\sim u\}\big),
$$
by splitting according to the mate of $u$ or leaving it unmatched.

## 4. The all-parameter recurrence

Fix $1\le p\le\lfloor m/2\rfloor$, $P=[p]$, $N=X\setminus P$. This covers every nonconstant labeling up to renaming points and exchanging class names. A constant labeling yields zero and can be discarded since two pure runs give one survivor.

For a nonempty antichain $F\subseteq\mathcal E$, set
$$
L_{=}(F)=\{E\in\mathcal E:\exists A\in F,\ A\subseteq E\},\qquad
L_+(F)=\{E\in\mathcal E:\nexists A\in F,\ E\subsetneq A\}.
$$
Then the least feature count for output **equal to** $F$ is $h(F,L_{=}(F))$. Indeed a finite family with minima $F$ consists entirely of supersets of these minima, and conversely coverage of $F$ with only such supersets suffices. The least count for output **containing** $F$ is $b(F)=h(F,L_+(F))$, since this forbids precisely proper domination of any requested error. Both claims use the good-error reduction. A nonempty realization with fewer than $d$ orders extends to exactly $d$ by repetition. Set $b(\varnothing)=0$ for the recurrence.

For a current antichain $F$ and a pool $R\subseteq\mathcal E$ of remaining sets incomparable with all of $F$, define $V_d(F,R)$ as follows. Take $I(A)$ to be all members of $\mathcal E$ incomparable with $A$ under inclusion.
$$
\begin{aligned}
 V_d(F,R)&=-\infty &&\text{if } b(F)>d,\\
 V_d(F,\varnothing)&=|F| &&\text{otherwise},\\
 V_d(F,R)&=\max\{V_d(F,R\setminus\{A\}),\
                  V_d(F\cup\{A\},R\cap I(A))\}
 &&\text{otherwise, for any }A\in R .
\end{aligned}
$$
Then
$$
\boxed{Q_T(m,d)=\max_{1\le p\le\lfloor m/2\rfloor} V_d(\varnothing,\mathcal E).}
$$

In fact $V_d$ maximizes the size of a subfamily of the output containing $F$ and drawn from $F\cup R$. The first line is valid because any realization of a larger request also realizes this request. At a feasible terminal the only choice is $F$. In the remaining cases splitting subfamilies on membership of $A$ gives exactly the two smaller pools. This proves the interpretation by induction on $|R|$. At the root every possible output is itself an eligible subfamily, giving the upper bound. Conversely a maximizing nonempty leaf gives explicit orders by the matching construction. Their full output cannot be larger by the upper bound. For example, the exact-output and containment tests need not agree. With two points per class and a single requested singleton mistake, an order can start at the other member of its class and then list the opposite class, then the mistaken point. The first transition realizes the request and the other good error is a different singleton. Exact singleton-only output is impossible, since the opposite polarity at the requested gap would have to contain an output error and is disjoint from the request.

This is a recurrence on the error poset with a graph test for each request, independent of any enumeration of permutations or tuples of features. It can take exponential time in $|\mathcal E|=(2^p-1)(2^{m-p}-1)$, even though the prescribed-family problem alone uses polynomial time in $2^m$.

## 5. Odd samples and the two ends of an order

Take $m=2n+1$, $n\ge1$, $|P|=n$, $|N|=n+1$. Let $R_n(d)$ count the maximum number of distinct survivors **of size $n$** at this labeling, allowing all orders. Define
$$
\mathcal U_j=\{S\subseteq X:|S\cap P|=\lfloor j/2\rfloor,\
                     |S\cap N|=\lceil j/2\rceil\},\qquad
W_j=|\mathcal U_j|=\binom n{\lfloor j/2\rfloor}\binom{n+1}{\lceil j/2\rceil}
\quad(0\le j\le n).
$$
We prove
$$
\boxed{R_n(d)=\sum_{j=1}^n\min(2d,W_j).}
$$

**Folding the cuts.** For an $n$-set $E\ne P$, write $i=|E\cap P|\in[0,n-1]$. Its predicted negative set must be $N\triangle E$, with $i$ positives and $i+1$ negatives. If this is the smaller side, it is in $\mathcal U_{2i+1}$. Otherwise the smaller side is $P\triangle E$, with $n-i$ of each class, in $\mathcal U_{2(n-i)}$. Thus
$$
j=\min(2i+1,2(n-i)).
$$
For odd $j\le n$ the inverse is $i=(j-1)/2$ and for even $j\le n$ it is $i=n-j/2$. This matches the groups $i=0,\ldots,n-1$ of $n$-sets with $i$ positives one to one with the ranks $j=1,\ldots,n$. For each rank every $S\in\mathcal U_j$ gives a unique target
$$
E=\begin{cases}N\triangle S& j\text{ odd},\\P\triangle S& j\text{ even}.\end{cases}
$$
Indeed these have size $n$, have the stated $i$, and recover $S$ by the same symmetric difference. The excluded $P$ would require a constant. Each order has only two candidate smaller sides of size $j$, its first and last $j$ entries. This proves the upper bound even without requiring alternation.

In a negative-first alternating order both ends start negative when read inward. At every gap the smaller side $S$ is in the corresponding $\mathcal U_j$, and the polarity just specified classifies both neighbors correctly. Its error has size $n$, the other has size $n+1$. Hence **every** size-$n$ error obtained in a collection of these orders survives. Distinctness of their union is exactly distinctness of the selected smaller sides, rank by rank.

**Geometry of the ranks.** Between consecutive ranks use inclusion, adding the prescribed class. Every such incidence graph is biregular with positive degrees by the independent permutation groups on $P,N$. The sizes are nondecreasing up to $n$. In passing to $j=2a$ the ratio is $(n-a+1)/a$ and in passing to $j=2a+1$ it is $(n+1-a)/(a+1)$, both at least one. Consequently there is a matching of every lower rank into the next one. For a collection of lower vertices, counting edges to its neighborhood gives expansion by at least $W_{j+1}/W_j$, so Hall's theorem applies.

Two chains from ranks $1$ to $n$ whose top sets are disjoint always give one such alternating order. List the additions of the first, the remaining point, and then the additions of the second in reverse. For even $n$ the remaining point is negative and for odd $n$ it is positive, so alternation holds through the center. At the top, one class is divided exactly in half between the two sets ($P$ for even $n$, $N$ for odd $n$). This class has positive even size. Thus $W_n$ is even by complementation in that class. The graph on $\mathcal U_n$ joining disjoint sets is regular by transitivity and has positive degree by the class sizes. It is bipartite by membership of a fixed point of the exactly divided class. It has a perfect matching by regularity and Hall.

**Saturation.** Use that perfect matching and extend chains down from every top vertex. Whenever all of rank $j+1$ occurs, match rank $j$ into it as above. Extend one occurrence of each matched upper set by its matched lower set. Extend all other occurrences by any allowed deletion. This covers rank $j$ and preserves the existing pairs. Hence $W_n/2$ orders suffice, and we may repeat them for any larger budget. Conversely rank $n$ requires at least $W_n/2$. Since the $W_j$ for $j\ge1$ are the sizes of these groups in another order, this proves
$$
\boxed{D_n=B_n=W_n/2.}
$$
This argument for $D_n$ uses only bipartite matching.

## 6. Intermediate budgets

For completeness we give the routing argument for simultaneous sharpness of all ranks at smaller budgets. It adapts the odd-cut proof in [our growth-function proof](../decision-stump-growth-function/proof.md). All symmetries below preserve classes.

Let $t=2d\le W_n$ and take $k+1$ the least positive rank with $W_{k+1}\ge t$. Then $0\le k<n$ and $W_k<t$, including $W_0=1$. Build an undirected graph.

* Use $t$ starts, all outputs, one labeled by each member of $\mathcal U_k$ and $t-W_k$ free starts.
* For every set at every rank from $k+1$ through $n$, join an input and an output with that label by an internal edge.
* Join each output below $n$ to all inputs at the next rank whose labels contain its own label. Join a free start to all inputs at $k+1$.
* Join top outputs with disjoint labels.

The order is even. Give each start total weight one uniformly on upward edges. At each higher rank $j$ assign weight $1-t/W_j$ to every internal edge. Split the remaining $t/W_j$ at each output equally among its upward edges, or among its disjoint neighbors at the top. These latter prescriptions agree at both ends of top edges by regularity. All weights are nonnegative. The upward edges entering each rank have total weight $t$ and split equally among inputs by transitivity. Thus each vertex has weighted degree one.

We show that the graph has a perfect matching. Write $c(A)$ for the weight leaving a vertex subset $A$. An odd set inducing a bipartite subgraph has $c(A)\ge1$, since subtracting the total weighted degrees of the two color classes cancels internal edges and leaves a nonzero integer bounded in absolute value by $c(A)$.

If any odd set violates this bound, take an odd set $A$ minimizing $c(A)$, breaking ties by smallest cardinality. For every transposition within a class, acting on labels and fixing free starts, the image $B$ has the same cut weight. If $A,B$ overlap but differ, either their intersection and union are odd or their two differences are odd. In the former case use
$$
 c(A)+c(B)\ge c(A\cap B)+c(A\cup B)
$$
and in the latter use
$$
 c(A)+c(B)\ge c(A\setminus B)+c(B\setminus A).
$$
The respective slacks are twice the weight between the two differences and twice that from the intersection to the exterior of the union, by counting edges. Both terms on the right would have to be minimal, with one on a smaller odd set, a contradiction.

If $A$ is disjoint from its image under a swap of points $a,b$, no vertex in $A$ is fixed. Every label there contains exactly one of $a,b$. Color by membership of $a$, flipping the bit on inputs. Containment forces agreement of the membership bits, while disjointness forces disagreement. Thus all edges in $A$ are properly colored, impossible. Otherwise $A$ is invariant under every within-class swap. These swaps generate a group transitive on the top outputs because both class counts are fixed there. One of $A$ and its complement contains no top output and has only input-output edges. This side is odd as the graph order is even, again impossible.

So every odd cut has weight at least one. Deleting any vertex set $U$ leaves at most $|U|$ odd components, since the weights of their cuts all go to $U$ and sum to at most $|U|$. Tutte's 1-factor theorem gives a perfect matching.

Follow the matched edges upward from each start, continuing from the output when arriving at an input. For any split label either its internal edge is matched or both its input and output match externally. Thus paths never merge and all externally matched labels trace back to starts. The top matching pairs the $t$ paths with disjoint ends. They give $t$ distinct labels at each rank above $k$. Assign a free start any allowed rank-$k$ subset of its successor. Rank $k$ is fully covered, and the downward extension of §5 fills all lower ranks. Ignore rank zero. Turning the pairs into orders gives the required count at all ranks, proving the formula for $R_n(d)$.

## 7. Ceiling rigidity for odd samples

For any antichain, a whole smallest occupied rank can be replaced by its immediate upper shadow (all one-point enlargements), or a whole largest occupied rank by its immediate lower shadow (all one-point deletions). The result is still an antichain with the replacement disjoint from the retained sets. Indeed comparability in the potentially overlapping direction would already have made an old set comparable. We may restrict a shadow to $\mathcal E$ when needed. These replacements are counting arguments only.

Let $m=2n+1$ and $1\le p=|P|\le n$. Replace ranks below $n$ upwards within $\mathcal E$. At rank $j<n$ each set has at least $2n+1-j-1$ allowed enlargements, since it cannot fill $N$ and at most one addition fills $P$. Each enlarged set has at most $j+1$ predecessors. As $2n-j>j+1$, a nonempty replacement strictly grows by edge counting. Replace ranks higher than $n$ downwards. All deletions stay in $\mathcal E$. A $j$-set has $j$ deletions, each arising from at most $2n+2-j$ sets, giving strict growth for $j>n+1$. For $j=n+1$ the inclusion graph to rank $n$ is regular of positive degree and connected. Any two $n$-sets are linked by single exchanges through their unions and every larger vertex has a neighbor. A nonempty proper part of the upper rank therefore has strictly more neighbors than its size, since equality in edge counting would isolate a component. The allowed sets omit all supersets of $P$, so the replacement is proper.

We end with at most
$$
\binom{2n+1}n-\binom{2n+1-p}{n-p}
$$
sets. Thus the ceiling $\binom{2n+1}n-1$ requires $p=n$ and no rank changes, hence all $n$-sets except $P$. By §5 the **first** feature count giving the unrestricted odd ceiling is exactly $D_n$. This strengthens the odd ceiling in the prior work. Also $Q_T(2n+1,d)\ge R_n(d)$ with equality for $2d\le n+1$ by the transition bound, and for $d\ge D_n$.

## 8. Ceiling rigidity for even samples

Let $m=2n$. We claim the exact ceiling is $\binom{2n}{n-1}$, and equality requires balanced labels and the full $(n-1)$-level. Kudriashov proved that this value is attained and that it is exact for $m=4,6$. The numerical bound also follows from Kudriashov's local lemma and Milner's theorem (E. C. Milner, A combinatorial theorem on systems of sets, J. London Math. Soc. 43 (1968), 204–206), because the complements of the survivors form an intersecting antichain. The argument below also gives the equality case. For $n=1$ both labels must occur to have any cut, and then the sole survivor is $\varnothing$. Assume $n\ge2$.

**A shadow estimate.** If $K$ is a family of $n$-sets on $2n$ points with no complementary pair, its lower shadow $\partial K$ satisfies
$$
|\partial K|\ge |K|.
$$
Equality with $K\ne\varnothing$ requires $|K|=\tfrac12\binom{2n}n$.

Two $n$-sets here are disjoint exactly when they are complementary, so $K$ is an intersecting family. The estimate is therefore a case of Katona's shadow theorem for intersecting families (G. Katona, Intersection theorems for systems of finite sets, Acta Math. Acad. Sci. Hungar. 15 (1964), 329–337). We include a short proof by Katona's cycle method.

Choose a uniform cyclic ordering. Let $k$ be the number of length-$n$ intervals in $K$. Then $k\le n$ since opposite starts are complementary. For $k>0$ these intervals give at least $k+1$ length-$(n-1)$ intervals in the shadow. Their starts include the $k$ starts and their translates by one, whose union grows since a nonempty proper subset of the cycle is not translation-invariant under a single step. Hence the shadow interval count is at least $(n+1)k/n$, strictly if $0<k<n$. The expected interval count for a family at rank $j$ is $2n$ times its density at that rank, by symmetry. Taking expectations proves the estimate since $\binom{2n}{n-1}/\binom{2n}n=n/(n+1)$.

For equality, $k$ must always be $0$ or $n$. When $n\ge3$, an adjacent swap changes $k$ by at most two, since only two length-$n$ intervals contain exactly one swapped position. Such swaps connect all arrangements. If $K$ is nonempty, some ordering has $k>0$, so $k=n$ always and the density is half. For $n=2$ a family of one edge has two shadow points and two distinct edges have at least three, so equality for a nonempty family of size at most three requires size three.

**Application to transitions.** Let $F$ be the output. For every $E\in F$, the opposite polarity at its gap has error $X\setminus E$. By §2 this error strictly contains a good error, hence strictly contains some member of $F$. In particular, if $|E|\ge n$, there is a member of $F$ of size at most $n-1$ disjoint from $E$.

Let $K$ consist of all $n$-subsets of members of $F$ of size at least $n$. By downward shadows as in §7, $|K|$ is at least the number of those members. Indeed for $j>n$ the deletion ratio $j/(2n-j+1)$ exceeds one. Also $K\subseteq\mathcal E$. It contains no complementary pair. If $S\subseteq E$ and $X\setminus S\subseteq E'$ witnessed such a pair, a smaller survivor inside $X\setminus E$ would be contained in $E'$, contradicting the antichain property.

Raise the members of $F$ of size at most $n-1$ to rank $n-1$ by upper shadows restricted to $\mathcal E$, obtaining $J$. For $j\le n-2$ each old set has at least $2n-j-1$ allowed extensions, since the larger class cannot be filled, and each new one has at most $j+1$ predecessors. Thus size increases strictly if any rank changed. No member of $J$ can be in $\partial K$, since this would place an original small survivor inside a larger one. Therefore
$$
 |F|\le |J|+|K|\le |J|+|\partial K|\le\binom{2n}{n-1}.
$$
For equality, $J$ and $\partial K$ partition the whole rank. Both consist of allowed sets, so neither class can have size below $n$. With balanced classes, $K$ omits both $P$ and $N$, a complementary pair, and hence has size strictly below half the rank. Equality in the shadow estimate forces $K=\varnothing$. Strict growth below rank $n-1$ now gives the required full level.

## 9. Even samples, construction and exact threshold

Take $m=2n$, $|P|=|N|=n$, and put
$$
 V_i=\binom ni\binom n{i+1},\qquad 0\le i<n.
$$
The maximum number of survivors of size $n-1$ at this labeling equals
$$
\sum_{i=0}^{n-1}\min(d,V_i).
$$
Consequently the first feature budget at the unrestricted even ceiling is
$$
\boxed{D^{\rm even}_n=\max_i V_i
=\binom n{\lfloor(n-1)/2\rfloor}\binom n{\lfloor(n+1)/2\rfloor}.}
$$
Here the displayed product uses $i=\lfloor(n-1)/2\rfloor$.

In fact targets with $i$ positive mistakes correspond to a predicted negative set with $i$ positives and $i+1$ negatives. Pair the layers $i,n-1-i$. For $i\ne n-1-i$ there are just two such gaps, at $2i+1$ and $2(n-1-i)+1$ points from the left. Each has at most one polarity with $n-1$ errors. These equal-size layers therefore contribute at most $2\min(d,V_i)$ together. For a self-paired layer there is a single gap, giving $\min(d,V_i)$. This proves the upper bound without assuming alternation.

For the construction take orders starting negative and alternating. At odd gaps the good polarity predicts negative on the prefix and has $n-1$ errors. The bad one has $n+1$. At even gaps both polarities have $n$ errors. Hence all targets produced survive. At index $i$ the possible odd prefixes form a layer of $V_i$ sets with the specified counts. Join consecutive layers by inclusion, adding one point of each class. Every full chain gives an order by listing the initial negative, each new positive then new negative, and finally the unused positive.

Here is an explicit routing argument for $d$ chains with $\min(d,V_i)$ distinct vertices per layer. Send $d$ units through the layered network from a common source to a common sink. Split each vertex of layer $i$ into an input and an output with an arc of lower and upper capacities
$$
[\lfloor d/V_i\rfloor,\lceil d/V_i\rceil].
$$
All other forward arcs (source, inclusions and sink) have bounds $[0,d]$. Close the network by a sink-to-source arc fixed at $d$. A fractional circulation sends $d/V_i$ through each vertex, using uniform flow on each interface by biregularity, including the source and sink interfaces. This can be made integral. Indeed a nonempty subgraph of nonintegral arcs has no vertex of degree one by flow conservation. On an undirected cycle of such arcs, increase along a traversal and decrease against it by the smallest positive distance to the next integer in the respective directions. This preserves conservation and integer bounds and reduces the number of nonintegral arcs. Repeat to termination. Removing the return arc and successively tracing positive unit paths gives $d$ chains by acyclicity. The capacity intervals force exactly the claimed distinct counts. Finally $V_{i+1}/V_i=(n-i)(n-i-1)/((i+1)(i+2))$ is at least one exactly when $2i\le n-2$. This locates the maximum and proves the threshold using §8. For the lower bound, covering layers $i$ and $n-1-i$ together needs $2d\ge2V_i$, or $d\ge V_i$ when the two layers coincide.

The two rank formulas in §§5 and 9 count specified error sizes under balanced labels. The general recurrence of §4 maximizes over all error sizes and all class sizes.

## 10. Exactly when every transition can count

For odd $m=2n+1$, equality $Q_T=d(m-1)$ holds precisely for $2d\le n+1$. Sufficiency is due to Kudriashov (Kudriashov's condition $m\ge4d-1$ is the same) and also follows from §5. Necessity follows because all orders must alternate and hence, after class naming, start and end negative. Both end transitions give errors $N\setminus\{z\}$ and their $2d$ endpoints must be distinct.

For even $m=2n$ with $n\ge2$, equality holds precisely for $d\le n-1$, with the sole exception $(n,d)=(3,2)$. Again every order would have to alternate. Reverse if necessary to put the negatives first in the alternating pattern $b_1,a_1,\ldots,b_n,a_n$, with $b_i$ negative and $a_i$ positive. The errors at gaps $1$ and $2n-2$ are
$$
 N\setminus\{b_1\},\qquad (N\setminus\{b_n\})\cup\{a_n\}.
$$
All first negatives must be distinct and no last negative can equal any first negative, proving necessity.

At $n=3,d=2$, this necessity argument would force a common $b_n$. Exchanging class names and reversing each order also forces a common $a_1$. But the third gap then gives the same $\{a_1,b_n\}$ on both features, a contradiction. A single alternating order works for $n=3$ by the same two-size calculation below, with only one shift.

For $n\ne3$, fix $a_1$ and $b_n$. Take $n-1$ simultaneous cyclic shifts of the remaining positive list and the remaining negative list, keeping the fixed points in place. At odd gaps $2i+1$ the good error is the first $i$ positives together with the negatives after the first $i+1$, for $0\le i<n$. This error of size $n-1$ contains $a_1$ or $b_n$. At even gaps $2i$ it is the last $n-i$ positives and the first $i$ negatives, for $1\le i<n$, of size $n$, containing neither fixed point. Thus there is no proper inclusion. Within each size the positive count determines the gap. For $n\ge4$, a nonempty proper segment of a cyclic list has distinct translates (its first point is determined by the missing predecessor). At odd gaps use the negative suffix when $i\le n-3$, the positive prefix when $i=n-1$, and the positive prefix also when $i=n-2$ since it includes $n-3\ge1$ rotating entries. At even gaps use the first $i$ negatives if $i<n-1$, otherwise the last positive. For $n=2$ one feature suffices. Any sublist works.

## 11. A longer exact odd range and the need for mixed error sizes

The single-rank formula of §5 need not give the whole optimum. We give an explicit longer range with a different formula. For $c\ge1$ let
$$
 r(c)=\min\{r\ge2:\binom r2\ge c\},\qquad a_c=n-r(c).
$$
For $n\ge8$, put $b=n-2$. For every $1\le d\le b+a_b$ we have
$$
\boxed{
Q_T(2n+1,d)=(2n-2)d+
\max\left(\{\min(2d,n+1)\}\cup
\{c+\min(2(d-c),a_c):1\le c\le\min(b,d)\}\right).
}
$$
The right side is an upper bound for every $d$. Here $a_c\ge4$ for $1\le c\le b$, because $\binom{n-4}2\ge n-2$ for $n\ge8$.

### Upper bound by end runs

Assign each distinct survivor to just one good transition generating it. Credit a feature with the number assigned to it. Relative to a baseline of $2n-2$ per feature, only features credited at least $2n-1$ matter for an upper bound. If any such feature exists, there are at least $2n$ monochromatic runs, so both classes have at least $n$ points. Name the negatives the larger class.

* With $2n$ transitions the feature is alternating and its two ends yield the errors $N\setminus\{z\}$ for the endpoint negatives $z$. Its excess credit above baseline is at most the number of these two transitions assigned.
* With $2n-1$ transitions all must be assigned for positive excess. There are $n$ runs of each class. The positives are singletons and exactly one negative run is doubled. Reverse to start positive. If the last negative run is a singleton it supplies an assigned $N\setminus\{z\}$, accounting for the unit excess.
* In the remaining case the order has the form
$$
p_1,b_1,p_2,b_2,\ldots,p_n,b_n,b_{n+1},
$$
with $p_i$ positive and $b_i$ negative. Call it a doubled-end order and count only those credited all $2n-1$ transitions. Let $c$ be their number.

Write $s$ for the sum of the positive excesses outside these $c$ orders. Thus $s\le 2(d-c)$ and there are at least $s$ distinct surviving singleton-deletion errors $N\setminus\{z\}$. This proves the $c=0$ bound.

For $c>0$, the last pairs $U=\{b_n,b_{n+1}\}$ must all be different, since the last transition yields $N\setminus U$. Their union has size at least $r(c)$. No $z$ above belongs to this union, since $N\setminus U$ would dominate $N\setminus\{z\}$. Also the first negative $x=b_1$ of any one doubled-end order yields the second error $(N\setminus\{x\})\cup\{p_1\}$. Its survival forces $x$ outside every last pair and different from every $z$, by the same proper-inclusion test. Thus $s\le n-r(c)$. This proves the asserted bound for $1\le c\le b$.

Finally each doubled-end order uses an assigned $P\setminus\{p_1\}$ at its first gap, and its penultimate transition gives $(P\setminus\{p_n\})\cup U$. Thus all its first positives are distinct across these orders and no last positive can be one of them. So $c\le n-1$. If $c=n-1$, all last positives are the same remaining point. No additional feature with $2n-1$ transitions can have positive excess, since its first positive after reversal would either repeat an assigned error or dominate the displayed penultimate error. An alternating feature must lose at least one assignment as well. At its two gaps with a two-point smaller side, the two good errors have form $(P\setminus\{p\})\cup\{z\}$ with different $p$ (the two outermost positives). At least one is dominated by a first error of a doubled-end order. Thus every remaining positive excess is one and requires **both** end singleton deletions assigned, as well as a loss at an interior gap. Hence $s\le d-c$ and $2s\le a_c$. Now
$$
 c+s=b+(1+s)\le b+\min(2(d-b),a_b),
$$
using $a_b\ge4$, $a_c\le a_b$. Here $1+s\le1+a_b/2\le a_b$, and $d-b\ge1+s$ since $s\le d-c=d-b-1$. This completes the upper bound.

### Construction

Take the largest maximizing $c$, with $0$ indexing the first term. If $c=0$, we have $d\le n+1$ because for $d>n+1$ the term $b+\min(2(d-b),a_b)$ exceeds $n+1$. Then $W_2=n(n+1)\ge2d$ and §5 realizes the bound. Now suppose $c\ge1$. Write $a=a_c$, $t=d-c$. We have $t\le a$. This holds for $c=b$ by the budget restriction. If $c<b$ and $t>a$, then $a_{c+1}\ge a-1$, so $c+1$ also attains at least $c+a$, contrary to the choice of $c$.

Choose distinct positives $u,v$. Partition $N$ into a point $x$, a set $Y$ of size $r(c)$, and a set $Z$ of size $a$. Fix distinct $z_0,z_1\in Z$.

Use $c$ doubled-end orders of the displayed form with these choices.

* The positive lists are distinct cyclic shifts on $P\setminus\{u,v\}$ followed by $v,u$. There are $n-2\ge c$ available.
* The negative lists begin with $x$ and end with $z_1,z_0$ followed by a pair $U\subseteq Y$, different for each order. Fill the unused positions with any permutation of the unused negatives.

The good errors are
$$
 S_i=\{\text{last }i\text{ positives}\}\cup\{\text{first }n-1-i\text{ negatives}\}
 \quad(0\le i<n),
$$
$$
 L_i=\{\text{first }i\text{ positives}\}\cup\{\text{last }n+1-i\text{ negatives}\}
 \quad(1\le i<n).
$$
They have sizes $n-1,n+1$ respectively. Every $S_i$ contains $u$ or $x$ and every $L_i$ avoids both. Distinctness at a fixed $i$ for $S_i$ follows from the positive cyclic segment for $3\le i\le n-1$, and from the omitted negative suffix of length $i+2$ for $i=0,1,2$ (its intersection with $Y$ is $U$). For $L_i$ use the positive cyclic segment up to $i=n-3$ and the terminal negative triple or pair for $i=n-2,n-1$. The positive count distinguishes indices within each size.

Use $t$ more orders alternating from negative to negative. Fix their positive list with ends $u,v$. In each negative list place a cyclic shift of $Z$ into the first two and last $a-2$ positions, in that order. Fill the intervening positions with $N\setminus Z$ in a fixed order. Both the first two and the last two negatives belong to $Z$ since $a\ge4$. Choose $t$ distinct shifts so their first and last points together cover $\min(2t,a)$ points. These pairs are the edges of a cycle on $a$ points. Use a maximum matching or part of one, then if needed an incident edge for the single uncovered point, then arbitrary unused edges.

The new good errors $M_j$ have $j$ positive mistakes for $0\le j<n$, and each consists of the positive prefix of length $j$ from one end and the negatives excluding the first $j+1$ from the same end. Their size is $n$. At $j=0$ the distinct count is $\min(2t,a)$. For $j\ge1$ they contain exactly one of $u,v$, distinguishing the ends. For a given end the excluded negatives meet $Z$ in a nonempty proper cyclic segment, distinguishing all shifts.

No $S_i$ is contained in any $M_j$. For $i\ge2$ it contains both fixed positives. For $i=0$ it contains all of $Z$ and for $i=1$ all but $z_0$ of $Z$, while $M_j$ misses at least one point of $Z$ and at least two if $j\ge1$. Also $S_1$ contains $u$, absent in $M_0$. No $M_j$ lies in any $L_i$. Indeed $M_0$ contains $x$, and for $j\ge1$ the fixed positive excludes containment in $L_i$ for $i\le n-2$. Finally $M_j$ always contains a negative in $Z$ from the opposite end whereas $L_{n-1}$ has only the pair $U$ as negatives. This proves survival of all listed good errors by §2. Their count is
$$
 (2n-1)c+(2n-2)t+\min(2t,a),
$$
as required.

For example, for every $n\ge8$ and $d=n$, the term $c=n-2$ already gives excess $n+2$ above baseline, whereas §5 gives only $n+1$. Thus a count of balanced size-$n$ survivors alone misses a genuine improvement, even at the same balanced labeling. In fact any optimum here must use more than one error size. The lower bound exceeds $(2n-1)d$, forcing at least one fully credited alternating order. This forces balanced labels and some size-$n$ survivors, and §5 excludes having only that size. For $n=d=8$ the maximum in §11 is $10$ (at $c=6$), giving $Q_T(17,8)=122$ versus $R_8(8)=121$.
