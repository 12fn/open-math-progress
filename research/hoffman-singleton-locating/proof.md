# The locating chromatic numbers of the Hoffman–Singleton graph

**Theorem.** The Hoffman–Singleton graph has $\chi_L(H)=\chi_{NL}(H)=7$.

## Question, graph and definitions

We determine both parameters asked for in [Araujo-Pardo et al., §5 item 4, p. 17](https://arxiv.org/pdf/2612.25442v1#page=17). The [result sheet](README.md) quotes the question verbatim.

We use [§3, p. 5](https://arxiv.org/pdf/2612.25442v1#page=5). Points $(x,y)$ and lines $[m,b]$ are two disjoint copies of $\mathbb Z_5^2$. Point edges change $y$ by $\pm1$ at fixed $x$, line edges change $b$ by $\pm2$ at fixed $m$, and incidence means $y=mx+b$. The vertex numbers are $5x+y$ and $25+5m+b$, using residues from 0 to 4. Thus there are 50 vertices, each with two neighbours on its side and five on the other.

The diameter is two. At fixed $x$ or fixed $m$ there is a 5-cycle. Points of distinct first coordinates lie on a common line, and lines of distinct slopes meet, by division in $\mathbb Z_5$. For a nonincident point and line the residual $y-mx-b$ is either $\pm1$, in which case changing $y$ to $mx+b$ gives a common neighbour, or $\pm2$, in which case changing $b$ to $y-mx$ does so. Nonedges exist, for example $(0,0),(0,2)$.

Use the [definitions on p. 2](https://arxiv.org/pdf/2612.25442v1#page=2). A colouring $f$ is a surjection to $k$ colours, proper on every edge. Write $C_i=f^{-1}(i)$, $N(v)$ for the open neighbourhood and $S(v)=f(N(v))$ for its **set** of colours. Neighbour-location requires the pairs $(f(v),S(v))$ to be distinct. Location requires distinct vectors of distances to the $C_i$. The distance to $C_i$ is 0 at vertices of that colour, 1 if $i\in S(v)$, and 2 otherwise, since $C_i$ is nonempty. Thus the two properties agree for every colouring.

## Upper bound and the small palettes

Here is the witness from [Table 1, p. 6](https://arxiv.org/pdf/2612.25442v1#page=6) with colour indices decreased by one. Read each block by rows, in vertex order.

    points    lines
    21040     05531
    50142     30152
    21064     66415
    41356     55326
    60602     40133

The file `seven.txt` contains the blocks in succession. The standalone checker `check.py` constructs every pair by the edge relation. It tests properness and surjectivity, recomputes $S(v)$, computes distances by breadth-first search and compares all pairs for both requirements. It accepts. The Lean theorem `Hoffman.upper` separately verifies neighbour-location and properness in the kernel.

For at most five colours, embed the palette in five labels. In each class the distinct sets $S(v)$ would form an intersecting family on the other four labels, since same-colour vertices are nonadjacent and share a neighbour. From the 16 subsets one can use at most one from each complementary pair. This gives at most $5\cdot8=40$ vertices, impossible. This is the argument of Proposition 4.

## The six-colour Boolean problem

Consider the following SAT instance in mathematical notation. The variables $X_{vi}$ and $Y_{vi}$ for $v\in V$, $0\le i<6$, have the following constraints.

* Exactly one $X_{vi}$ holds per vertex, and each colour occurs at least once.
* On each edge $uv$, for every $i$, require $\neg X_{ui}\lor\neg X_{vi}$.
* Require $Y_{vi}\leftrightarrow\bigvee_{w\in N(v)}X_{wi}$.
* For every distinct $u,v$ and each $i$, require
  $$
  (X_{ui}\land X_{vi})\ \Longrightarrow
       \bigvee_{j\ne i}(Y_{uj}\mathbin{\mathrm{xor}}Y_{vj}).
  $$

Its models are exactly the desired colourings with their forced auxiliary bits. We give a problem-specific UNSAT certificate by splitting on entire columns of $X$. The verifier works directly on these constraints. The following rules justify its pruning and specify how to check the certificate independently of the program that produced it.

## 1. Projecting the missing colours

For any nonempty independent set $C$, let
$$
 M(C)=V\setminus(C\cup N(C)),\qquad
 T(C)=(|C|,|M(C)|),\qquad N(C)=\bigcup_{v\in C} N(v).
$$
In a prospective partition $C_0,\ldots,C_5$, column $i$ of the **missing** matrix is the indicator of $M(C_i)$. At a vertex of colour $a$, the own bit $a$ is fixed to zero. In the other five columns the bits are the complements of $Y$. Hence within each class the five-bit rows must all differ. This is the key restriction.

For $0\le j\le5$ define $L(n,j)$ to be the sum of the $n$ smallest numbers in the multiset
$$
 \left\{\,|W\cap\{1,\ldots,j\}| : W\subseteq\{1,\ldots,5\}\,\right\},
$$
retaining multiplicities. The cost $h$ occurs $\binom jh 2^{5-j}$ times. If a class has $n$ distinct rows, their total number of ones on any $j$ of its five columns is at least $L(n,j)$. Consequently for every subset $J$ of the six colours,
$$
 \sum_{i\in J}m_i\ \ge\
 \sum_{a=0}^5 L(n_a, |J\setminus\{a\}|),
 \qquad (n_i,m_i)=T(C_i).\qquad\text{(1)}
$$
The left side counts the same ones by columns. The Lean theorem `profile_bound` proves the threshold version of (1). Indeed, if $t$ is the $n$-th smallest price in a multiset, then $nt$ less the sum of $(t-p)_+$ over all its prices $p$ is exactly the sum of its $n$ smallest prices. Prices below $t$ each contribute their full discount and the remaining slots cost $t$. This holds even if many bit patterns cannot be realised in $H$.

The verifier enumerates all nonempty independent sets by deciding inclusion of the largest available vertex. Inclusion removes that vertex and its neighbours, exclusion removes just the vertex. Each set occurs once, since its decisions are forced. The catalogue determines the possible types and their frequencies $h(T)$. For multisets of six available types summing to 50 in the first coordinate, it tests (1) for every nonempty $J$. Repeating a type is allowed. The early budget check in `multisets` is (1) for all six columns.

Order the types in each surviving profile by increasing
$$
     4096\,h(n,m)\,2^{15-n}+64n+m.
$$
The catalogue verifies $n\le15$, and the last two terms resolve ties between different types. This order is only a relabelling. Equal types are consecutive. For each prefix $P$ of up to four types in this list of profiles, store the maximum $b(P)$ of the sum of the $m_i$ of the remaining types over all profiles extending $P$. Only prefixes admitting some profile need be considered.

## 2. Coverage under symmetry

Represent vertex subsets by the integer $\sum_{v\in C}2^v$. The four rows in `certificate/generators.txt` give permutations by their images of $0,\ldots,49$. The checker verifies bijectivity and that the image of every neighbourhood is the neighbourhood of the image. It forms the closure starting at the identity by multiplying by each generator. This is a group since it is a finite monoid of permutations. Only verified automorphisms are needed. There is no assumption about the order or completeness of the full automorphism group. The Lean file `Symmetry.lean` additionally checks the four permutations and proves closure under composition and invariance of neighbour-location under these changes of labels.

Each such permutation takes $M(C)$ to $M(gC)$ and preserves properness and all the signature inequalities. Permuting colour names also preserves them. For any solution ordered by type, choose a first class of its first type, breaking any tie arbitrarily. The checker verifies that **every** set of that type is an image of a certified first set $A$ of the same type. Apply the inverse automorphism to the solution.

Now hold $A$ fixed. Among the remaining classes of the second type and their images by the stabilizer of $A$, take the least mask $B$. Apply the corresponding stabilizer element to the entire solution and put that class second. This $B$ is minimal under the stabilizer, remains disjoint from $A$, and is no larger than any remaining class of the second type. Order ties among the remaining classes by mask. Thus it suffices to check the following branches.

* In the file for $A$, cover every disjoint $B$ of an allowed second type that is minimal under the stabilizer. The checker computes the stabilizer by testing all generated permutations and verifies each required record occurs exactly once.
* For the third and fourth sets, denoted $C,D$, try all allowed next types and disjoint sets of those types. If the second and third types coincide require $B<C$. If the third and fourth coincide require $C<D$. These comparisons concern the masks. There is **no** comparison of $A$ with $B$.

The argument above maps at least one representative of every hypothetical solution into the checked branches.

## 3. After three classes

Let $R=V\setminus(A\cup B\cup C)$. Group vertices by their three known missing bits and, within each pattern, separately into $A,B,C,R$. Call each resulting group a cell. A vertex is live if it has a neighbour in $R$, equivalently if it belongs to $N(R)$. A vertex outside $N(R)$ sees no remaining colour. This test applies to all vertices, including those in $R$.

In each cell of a known colour, the sets of remaining colours seen must differ. A live vertex can see any nonempty subset of three colours for purposes of the relaxation. There are seven such subsets, with costs (numbers of remaining missing bits) $0,1,1,1,2,2,2$. A vertex that is not live has the empty set, costing 3, so at most one is possible.

In an $R$ cell the own colour is one of the three remaining colours. For each possible own colour there are just two other remaining colours. A live vertex has the three possibilities costing $0,1,1$, and a vertex with no neighbour in $R$ has one possibility costing 2. Allowing all three own colours gives nine live slots and three other slots.

Write $k,z$ for the live and non-live counts in one cell, and $a_+=\max(a,0)$. These observations give the following necessary bounds and minimum charges.

| Cell | Largest $k$ | Largest $z$ | Charge |
|---|---:|---:|---:|
| Within a fixed known colour | 7 | 1 | $(k-1)_{+} + (k-4)_{+} + 3z$ |
| Within $R$ | 9 | 3 | $(k-3)_{+} + 2z$ |

The charges take the cheapest allowed possibilities, so their sum $p$ is a lower bound for the total ones in the three unassigned columns. A capacity violation discards the branch. Otherwise require $p\le b(P)$ at this three-type prefix. For a candidate next type $t=(n,m)$ further require $p\le m+b(Pt)$, since this is the largest corresponding sum among profiles with that next type. These tests relax any dependencies between cells. They each follow from a necessary inequality.

## 4. After four classes and the final check

Recompute $R$ after removing $D$, use the four known bits and the groups $A,B,C,D,R$, and recompute liveness. For each known class and pattern the live vertices can see three possible nonempty subsets of the two remaining colours. There can be at most one non-live vertex. In $R$ there are two choices of own colour, and for each the other colour is either seen or absent. Thus every $R$ cell has at most two live and two non-live vertices. These are the checks in `capacity`. The early check for the all-zero pattern is implied by the same bounds, since its total size is at most $4(3+1)+(2+2)=20$.

Any two remaining classes must bipartition the induced graph on $R$. Within a connected component fixing the colour of one vertex forces all colours by parity along walks. Breadth-first search either finds a conflict, proving that no bipartition exists, or gives two sides, unique up to exchange, also for isolated vertices. The verifier tries both orientations independently for each component except the first. Simultaneous reversal merely exchanges the final two colours. It omits assignments with an empty side. There is no final type-order restriction, so this exchange is always valid.

For every orientation left, `Residual::collision` recomputes, for every vertex examined, the six incident-colour bits by testing intersection of its neighbourhood with each of the six sets. It requires some class to have two equal words. A pair of equal words in a common class falsifies the last SAT constraint. A single completion lacking such a pair would stop the verifier with an error.


## Certificate format and verification

This is a split proof of unsatisfiability with finite subproblems at its leaves. Its evidence consists of the permutations, the covering first representatives and the second cases with their local checks. It trades verification time for a smaller certificate by specifying all deeper splits by the rules above. It uses no random sampling or hash-based identification of cases.

The files in `certificate/` are plain text. Apart from `generators.txt`, each has one four-integer header and one eight-integer row per second case, in decimal.

    n_A m_A mask_A stabilizer_size
    n_B m_B mask_B triples triple_passes quadruples quadruple_passes completions

The last five fields count the following events for this pair.

1. A third class is tried, after disjointness and tie checks.
2. Its capacities and charge pass the three-type test.
3. A fourth class is tried after the next-type budget check, disjointness and tie checks.
4. Its four-column capacities pass.
5. A bipartition with both sides nonempty is tested for a repeated signature, up to exchanging the last two colours.

These are branch counts. Some final assignments may have types beyond the retained profiles or repeat up to symmetry. Such extra tests can only make rejection harder. The verifier calculates all five fields again, requiring equality per case as an integrity check. It proves exclusion by checking coverage, pruning by the necessary conditions, and checking collisions at **every** surviving completion. Agreement on totals alone would be insufficient.

### Code audit guide

The standalone `verify.cpp` reads only the files under `certificate/`. It computes its own graph, group, lists of sets and bounds.

* `linked` tests an unordered pair of vertex numbers. `nearSet` computes the union of neighbourhoods by OR of seven tables on successive eight-bit chunks. These tables are built directly from the pair predicate.
* `independent`, `buildTree`, `multisets` and `record` construct the independent-set catalogue and profile prefixes. The least costs are computed by sorting 32 word prices for each projection size. The ordering keys use unsigned 64-bit arithmetic. There is no risk of overflow in those keys since the frequency is at most the total catalogue size.
* `readGroup`, `coverage` and `Replay::verify` check the permutations and the first and second levels. Full keys are compared even in hash tables. A missing orbit, missing record or duplicate causes rejection.
* In `Disjoint`, for each block of at most 64 candidates the checker stores the indices of the sets containing each vertex as a bit vector. Removing the indices for every forbidden vertex leaves precisely the disjoint candidates. A first index excludes intersections with $A$, and an index for fourth classes additionally excludes intersections with $B$. The latter is rebuilt for each new pair, separately for each required type.
* `Replay::replayPair` checks the third and fourth levels. `patterns` starts with the whole vertex set and splits each part by successive missing bits. `price` returns 1000 on a capacity violation, exceeding any three-column budget since there are only 50 vertices. `capacity` checks the four-column rule. `Residual::verify` expands breadth-first frontiers and `orient` recursively takes both component choices after fixing the first. The final signature is a number in $[0,63]$, so a 64-bit word records its occurrence in a given class without collisions.
* Parallelism is only across first-class files. The catalogue, group, prefix tree and files are read-only during the parallel loop. Each file has a separate verifier state. The global totals are accumulated under a critical section.

## Computation and conclusion

The complete independent replay terminated successfully. The [verification transcript](verification.log) gives the following counts. The first four rows refer to the checker before it begins expanding the second cases.

| Quantity | Count |
|---|---:|
| Nonempty independent sets | 14,134,825 |
| Different types | 65 |
| Surviving type multisets | 158,987 |
| Elements in the generated group | 252,000 |
| First-class representatives over 29 possible first types | 43 |
| Second cases | 529,324 |
| Third classes tried | 6,429,431,547 |
| Passing triples | 185,445,758 |
| Fourth classes tried | 79,014,584,489 |
| Passing quadruples | 15,117,370 |
| Complete orientations tested | 216,230,939 |
| Orientations with distinct signatures | **0** |

Suppose there were a six-colour neighbour-locating partition. Its type multiset satisfies (1), so it has a prefix in the tree after sorting. The symmetry argument puts it in a checked first and second case. Its third and fourth sets pass the necessary tests. Its last two classes induce one of the checked bipartitions up to their simultaneous exchange. That orientation has distinct signatures, contradicting the checked result. Thus six colours are impossible.

Together with the complementary-pair argument this gives the lower bound 7. The seven-colouring gives the opposite inequality. By the diameter-two equivalence,

$$
\boxed{\chi_L(H)=\chi_{NL}(H)=7}.
$$

The calculation is a computer-assisted proof. [README.md](README.md) gives commands, the trust boundary and the independent mutation tests.
