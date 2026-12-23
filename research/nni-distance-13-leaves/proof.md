# Nearest-neighbour interchange on 13 labelled leaves

## Statement and convention

In [Fack, Lievens and Van der Jeugt, §2 and §3](https://backoffice.biblio.ugent.be/download/324026/1127477), the ordinary binary coupling tree in $G_n$ has $n+1$ distinct leaf labels. Adjoining leaf 0 to its root gives an unrooted extended tree with $n+2$ leaves. The children are unordered. Conversely, delete 0, root at its former neighbour, and retain that degree-two root. These operations are inverse up to isomorphism. We use parentheses for the resulting rooted term, with 0 implicit.

A move on an internal edge replaces the current pairing of its four incident branches by either other pairing. This is precisely the rotation of §2, Fig. 2. In the term, orient the edge away from 0. If the child has branches $A,B$ and its sibling is $C$, the possibilities in this position are
```math
((A,B),C),\qquad ((A,C),B),\qquad ((B,C),A).
```
The fourth branch leads back towards 0, possibly just to 0. Thus edges incident to the root are included. Ordering children for free permits all three expressions. We count individual interchanges.

**Pair theorem.** The following two trees in $G_{11}$ have distance exactly **24**.

```text
S = ((((((1,2),3),4),5),6),(((((7,8),9),10),11),12))
T = (((((6,(7,2)),11),4),(((12,(8,1)),5),10)),(9,3))
```

Both the existence and the optimality assertions below are computer-assisted. We give the mathematical reductions, the finite tests and their justification. The rerun commands are in [README.md](README.md).

## The path

[The certificate](cert/diameter.path) lists $S$ through $T$, inclusive. Each term contains 1 through 12 once. For each of the 24 consecutive pairs, `check.py` computes the ten nontrivial splits as the leaf sets below the non-root internal nodes. Each set specifies the side excluding 0. Exactly one split is lost and one gained.

Here is why this suffices. A rooted tree without unary nodes is recovered from its clusters together with the singletons and the full leaf set. The parent of a proper cluster is its smallest strict superset in that family. Removing one nontrivial cluster contracts one internal edge, leaving just one ternary node. Thus the two trees in a step contract to the same tree. They give distinct binary resolutions of its ternary node and are adjacent. The [Lean witness](lean/Witness.lean) separately composes the local rotations, allowing zero-cost child swaps.

## Reduction by source cherries

At the source, replace the labels in each chosen cherry by one colour for that cherry. All remaining labels have separate colours, including 0, which we never recolour. For $S$ use $(1,2)$ and $(7,8)$. The source and target project to the first two lines of [row 66](cert/66.txt). At $T$ we can instead identify $(3,9)$, $(2,7)$ and $(1,8)$ for a [reverse check](cert/reverse.txt).

Consider the graph of unordered trees on that fixed multiset of colours. Use the same rotation rule, allowing loops and repeated neighbours. Colouring a labelled walk gives a coloured walk of the same length. Conversely, every coloured rotation can be performed in any representative. Choose an isomorphism to the term exhibiting the rotation and use the corresponding edge and branches in the representative. Thus a walk can be lifted from either end, step by step.

Every labelling in the fibre of the coloured source gives the original labelled source as an unordered tree. The only choices exchange the two members of individual cherries. Given any particular labelled target, lift a shortest coloured walk **backwards** from it. This proves equality of the labelled and coloured distances from the source, even if the target has symmetries. Every coloured tree has a labelling of the required multiplicities, so the maximum coloured distance equals the labelled eccentricity. No assumption that paths preserve cherries or common splits is used.

## Finite certificate

For a fixed multiset of twelve explicit leaves, give every coloured tree one integer slot. A certificate array stores $d(v)+1$ as one byte per slot. This leaves 0 for an unseen slot in the search. For economy the repository supplies a deterministic recipe to reconstruct these arrays, a compact record for each array, and a standalone alternative reconstruction inside the checker. Only one array is needed at a time.

For each row the compact record consists of the source, a proposed far tree, the maximum $M$, and the counts at distances $0,\ldots,M$. The counts refer to coloured trees. In the reverse check we give the endpoints and maximum and compute the counts from scratch.

The checker verifies the following conditions.

1. Every slot has a value in range. The only vertex at 0 is the specified source. The given far vertex has value $M$. Where supplied, every layer count agrees.
2. For every local triple of resolutions the largest and smallest distances differ by at most one.
3. Every positive vertex occurs in a triple with a smaller distance.

Indeed condition 2 forces the length of any walk from the source to $v$ to be at least $d(v)$, by summing the step inequalities. Conditions 1 and 3 give a descending walk from $v$ to the source of length $d(v)$, since each decrease is exactly one and the labels are nonnegative integers. The stored labels are therefore all exact distances.

## Indexing, coverage and implementation

These details describe [verify.cpp](verify.cpp), which does not use the search code. Write each bag as the string of its letters sorted in decreasing order. Compare strings lexicographically. This compares multiplicities from the greatest letter down, so adding a nonempty bag increases a key. A subset of occurrences gives a subbag, and enumerating all such subsets and deduplicating covers the distinct subbags.

A singleton bag has one term. For a larger bag $D$, list all splits into nonempty bags $A+B=D$, $A\le B$, in increasing order of $A$. Concatenate intervals for those splits. Write $N(A)$ for the number of terms on $A$ and use zero-based local ranks $i,j$. Within an interval use

| Split | Length | Local index |
|---|---:|---:|
| $`A<B`$ | $N(A)N(B)$ | $iN(B)+j$ |
| $A=B$ | $N(A)(N(A)+1)/2$ | $h(h+1)/2+l$, where $h=\max(i,j),\ l=\min(i,j)$ |

The first case is a Cartesian product, the second an unordered pair with repetition. The second enumerates successive blocks of lengths $1,2,\ldots,N(A)$. By induction each term has exactly one slot, since its unordered pair of child bags and terms is intrinsic. The same recurrence counts all slots. The search uses mixed radices with the smallest letter least significant, which gives exactly this bag order.

### Checking all edges without decoding a BFS tree

A local triple at the top of a bag is determined by three nonempty child bags $X\le Y\le Z$ summing to it, and a term in each. The checker finds every such triple by taking the splits $X+(Y+Z)$ and $Y+Z$ of the remainder. This works since $`X<Y+Z`$. It enumerates the full product of the three rank intervals, even when some choices are redundant. It computes the ranks for the three possible singleton branches by applying the pairing formula twice. In the unequal-bag case this composition is affine in the three ranks. `form` stores its constant and three coefficients by substitution. If any pairing uses an equal split it uses the full formula instead.

For rotations strictly lower down, fix a root split and fix one child term, then apply the same enumeration to the other child. For different child bags do both sides. For equal child bags, varying the first with every possible fixed second already does both, since the rank formula is symmetric. A context maps child ranks to slots in the whole tree. It is computed by composing the parent map with the indicated pairing with the fixed sibling. `below` uses a stride and offset for an unequal split and tabulates the composite for an equal split. `Walk` reuses lists of local triples for bags of at most six leaves, generated by the same recursion in increasing bag order. Induction on the number of leaves proves that these operations visit every edge, and every emitted triple is a genuine resolution triple. Coincidences and duplicates change none of the tests.

Counts are accumulated in 64 bits and rejected if they would require ranks at or above the implementation limit. For the actual inputs all ranks fit in 32 unsigned bits. Nonnegative affine index terms are bounded by the enclosing interval when evaluated on their domain. The unused final loop increment may wrap in unsigned arithmetic. Triangular indexing in the checker uses a 64-bit product. Its comparisons of distances use integers. Bits 0 through 6 contain the stored value, with bit 7 set upon witnessing descent. During the parallel top pass, overlapping accesses are atomic and writers only set the same bit. After the barrier, different root split intervals are disjoint. A failed inequality sets a shared failure flag and prevents acceptance.

### Two ways to obtain the labels

* [search.cpp](search.cpp) scans each BFS layer, decodes current ranks by split intervals and pushes to re-ranked neighbours. It caches small subtrees. This is an untrusted producer. In particular its floating-point estimate for inverting a triangular index plays no role in the checker. The checker neither inverts that formula nor follows producer parent pointers.
* The standalone mode of `verify.cpp` starts with just the source marked 1. In pass $r$ every resolution triple containing a mark $r$ assigns $r+1$ to its unmarked members. Newly marked vertices cannot propagate until the next pass. By induction this computes successive balls. This mode also applies the three local checks to the completed array. It needs no output from the BFS program.

## Pair computation

| Orientation | Cherries identified | Slots | Distance 22 | Distance 23 | Distance 24 |
|---|---:|---:|---:|---:|---:|
| From $S$ | 2 | 3,774,320,550 | 2,342,717 | 13,420 | 1 |
| From $T$ | 3 | 1,979,000,100 | 1,232,772 | 6,233 | 1 |

The forward array was produced by the BFS and passed all three checks. The reverse array was computed independently by the second method. In each case the other displayed endpoint occupies the unique slot at 24. The word “unique” here concerns a coloured state. In each orientation the labelled trees in that slot are obtained by permuting the members of the identified cherries.

In particular either computation supplies the lower bound for the displayed pair. The explicit labelled path supplies the matching upper bound. This proves the pair theorem.

## From one pair to the entire graph

It suffices to consider one source per unlabelled unrooted tree shape. Given any two labelled trees, relabel them simultaneously to send the first to the chosen representative. The second may then be any labelling of any shape, all of which are covered by the computation from that representative. The relabelling may move label 0. This is legitimate in the extended tree, where 0 is an ordinary labelled leaf and all internal edges allow both rotations.

Here is the independent coverage test in [check.py](check.py). The degree sum shows that an unrooted binary tree with 13 leaves has 11 internal vertices. Deleting the leaves gives a tree on 11 vertices of maximum degree three. Conversely at a vertex of degree $r$ attach $3-r$ new leaves. This reconstruction is unique up to isomorphism and yields $33-2\cdot10=13$ leaves. Thus skeletons as used by Fack et al. in §3 classify the source shapes.

Start with one vertex. At each stage attach one new vertex to any vertex of degree less than three and discard duplicates. Every eligible tree on at least two vertices has a degree-one vertex whose deletion gives an eligible predecessor. Replacing the predecessor by an isomorphic copy does not lose the attachment, since **all** available vertices are tried. Duplicates are identified by the least of the rooted parenthesis codes over all roots. At each vertex the child codes are sorted and concatenated inside parentheses. Balanced parentheses give unique parsing, so rooted equality is equivalent to rooted isomorphism by induction. Taking the minimum over roots therefore tests unrooted isomorphism.

The checker removes the skeleton of each supplied source from the generated set exactly once and requires that the set be exhausted. It also checks the source colour condition. This calculation uses no part of the rooted shape generator in `sources.py`.

### Independent check on the sizes of the quotients

For an involution swapping $r$ disjoint pairs of distinct labels and fixing $s$ others, let $F(r,s)$ count fixed unordered binary terms on the labels. Here $F(0,1)=1$. For $2r+s\ge2$,
```math
2F(r,s)=
\sum_{\substack{0\le i\le r,\,0\le j\le s\\0<i+j<r+s}}
\binom ri\binom sj F(i,j)F(r-i,s-j)
+[s=0]\,2^r F(0,r).
```
Temporarily order the two children at the root, which is a twofold choice because their distinct label sets are nonempty and disjoint. If the permutation fixes each child, the first receives some full orbits, giving the sum. If the children are exchanged there can be no fixed label. Choose one of each pair for the first child, choose its tree freely, then the other child is determined. These cases exhaust the possibilities.

With $p$ colour pairs the coloured trees are the orbits of the group of $2^p$ independent swaps on distinct-tip terms. An orbit contributes exactly the group order to the sum of stabilizer sizes, by the orbit-stabilizer formula. Counting the same incidences permutation first gives the number of slots as
```math
2^{-p}\sum_{i=0}^p\binom pi F(i,12-2i).
```
The Python checker compares this count with the sum of every row. This verifies the sizes without using rank intervals.


## Diameter, radius and extremal pairs

**Theorem.** The diameter of $G_{11}$ is 24 and the radius is 23. The diametral unordered pairs comprise two orbits under simultaneous permutation of the 13 labels. There are $6{,}227{,}020{,}800$ such unordered pairs.

The completed finite checks give the following totals. A row here groups several source shapes. The file numbers refer to `cert/`.

| Files | Pairs of tips identified per source | Sources | Slots per source | Sources at eccentricity 23 | Sources at eccentricity 24 |
|---|---:|---:|---:|---:|---:|
| 1–6 | 6 | 6 | 286,250,580 | 6 | 0 |
| 7–30 | 5 | 24 | 544,982,130 | 24 | 0 |
| 31–57 | 4 | 27 | 1,038,217,950 | 27 | 0 |
| 58–65 | 3 | 8 | 1,979,000,100 | 6 | 2 |
| 66 | 2 | 1 | 3,774,320,550 | 0 | 1 |

The 66 checks comprise 62,435,280,600 slots in total. The array checks and skeleton coverage imply the diameter and radius assertions by taking the maximum and minimum of the eccentricities. In particular **no** labelling of a second tree was excluded for lack of symmetry.

The only rows with maximum 24 are [64](cert/64.txt), [65](cert/65.txt) and [66](cert/66.txt), and each has a single coloured state in that layer. In row 66 the pair $S,T$ realizes it. The skeleton of $T$ is the source shape of row 65. For row 64 the following pair $U,V$ realizes it. Both its shapes are the source shape of row 64.

```text
U = ((((1,2),3),4),(((5,6),((((7,8),9),10),11)),12))
V = ((6,(7,1)),(((12,((4,(5,(2,8))),10)),(9,3)),11))
```

See [the second path](cert/second.path) and [Lean check](lean/Second.lean). Its projection identifies $(1,2)$, $(5,6)$ and $(7,8)$ at $U$. As before, the endpoint check identifies the far vertex in the array, while the path is a separate upper certificate.

To prove completeness of the classification, take an arbitrary diametral pair and fix one endpoint. Its shape must lie in these three rows. For each such shape take the corresponding endpoint of one of our displayed pairs. Permute labels to align that endpoint exactly with the representative source in its row. Do the same to the arbitrary pair. Both other endpoints must now project to the unique far state in this row. Choose a colour-preserving isomorphism. Restoring the labels shows that the two other endpoints differ only by swaps inside the source cherries. These permutations fix the common source. Undoing the alignment proves equivalence under simultaneous relabelling, with endpoint exchange allowed. The two displayed pairs are inequivalent because their sets of endpoint shapes are disjoint.

### Counting labelled pairs

For an unordered pair $`\{X,Y\}`$ of different trees let $a$ count label permutations fixing both individually and $b$ count those exchanging them. These classes are disjoint and exhaust its stabilizer. Each orbit has size $13!/(a+b)$.

[The symmetry checker](classify.py) takes both halves of each internal split, so it allows permutations moving leaf 0. For each label record the sorted list of sizes of the halves containing it. A map between two trees preserves these lists. Within corresponding classes the checker enumerates all bijections, accepting exactly those sending the complete split family of **each** tree to the required family. Split families characterize trees by the cluster reconstruction above, and inclusion of one family in another of the same size is equality. This proves the small enumeration exhaustive.

| Pair | $a$ | $b$ | Unordered labelled pairs |
|---|---:|---:|---:|
| $S,T$ | 2 | 0 | 3,113,510,400 |
| $U,V$ | 1 | 1 | 3,113,510,400 |

[The orbit certificate](cert/orbit.txt) gives these two rows and their sum. No division by two is needed after this calculation, since the exchanging permutations were already included in the stabilizer. This completes the proof.

