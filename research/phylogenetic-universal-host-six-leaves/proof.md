# The six-leaf threshold is 19

All trees here are unrooted and binary, with distinct labels on the leaves, no other labels and all internal degrees three. A restriction is the minimal connecting subtree with degree-two vertices suppressed. Agreement means a label-preserving isomorphism after restriction. We prove that **some** 19-leaf tree agrees on six labels with **every** opponent on those labels, and that for **each** 18-leaf tree there is an opponent agreeing on **no** six labels. The upper bound has a short proof by hand. The lower bound uses the supplied finite witness list.

## 1. A 19-leaf host

Join three branches to a central vertex. At the first fork of each branch let the two daughter subtrees have respectively
$$
 (3,3),\qquad (3,3),\qquad (3,4)
$$
leaves. Use any full binary shapes below those forks and any labelling. Write $R_1,R_2,R_3$ for the sets of labels of the branches, called rows. A branch is viewed as rooted at its point of attachment, looking into the branch. A rooted triple $ab|c$ pairs $a,b$ below the fork separating them from $c$.

**Two-colour lemma.** In any rooted binary tree with at least two red and at least two blue leaves, at least five coloured leaves altogether, there is a rooted triple pairing two leaves of one colour against one of the other. Indeed, take the first fork of the restriction to the coloured leaves. At least three leaves have one colour, say blue. One child contains at least two blue leaves. If the other child contains a red leaf we are done. Otherwise all red leaves are with those two blues and the other child has a blue leaf. This gives the other pairing. Extra uncoloured leaves do not affect the argument.

We use two direct ways of finding agreement.

* At a vertex in each tree, if the three branches can be matched with two common labels in each matched pair, choose such pairs. In either restriction the three cherries meet at one vertex.
* Cut an edge of each tree and match the sides bijectively. If each matched pair of sides contains a common **rooted** triple, the six labels agree. In both restrictions we join the roots of the two triples by an edge. In particular, one tree may supply a red-blue split at the first fork on a side. If the other side matched to it contains at least two labels of each colour and at least five in total, the lemma supplies the common rooted triple. We may also choose a triple directly if we can pair two labels on one side of a fork against one on the other in both trees.

In an arbitrary opponent choose a vertex whose three branches have at most nine leaves each. To find one, repeatedly walk into a component containing at least ten leaves if one exists. The reverse component has at most nine leaves, so this walk in a finite tree cannot revisit a vertex. It ends at an internal vertex. Write $C_1,C_2,C_3$ for the three nonempty sets of labels, called columns, and put $m_{ij}=|R_i\cap C_j|$. Call an entry large if it is at least two. Each row has a large entry.

First, **no two rows can have all their large entries confined to the same one column** in a counterexample. Each then has at least four labels there. The remaining row has at most one label there, by the bound nine. Cut the host edge leading to this remaining row and the opponent edge leading to the crowded column. Match the crowded column to the union of the two crowded rows. We have a common rooted triple there by the two-colour lemma, with those rows as colours. In the remaining row all but at most one label are outside the crowded column. Its two daughters, each originally of size at least three, give the colours for a second application of the lemma. This yields agreement.

If the large entries contain a permutation, use the first way of finding agreement. Otherwise there is a column $S$ with no large entry. Indeed, the only other obstructions to a matching by Hall's theorem would be an empty row or two rows confined as above. Write $A,B$ for the other columns. They each have at least $19-3-9=7$ labels.

**Every entry in $A,B$ is large** in a counterexample. Suppose row $i$ has at most one in $A$. It has large entries only in $B$. Each other row must therefore have at least two in $A$ by the confinement argument. Together they have at least six in $A$. Cut at row $i$ and column $A$ and match $A$ to the other two rows. The two-colour lemma gives agreement on that side, and again on the other side because all but at most one label of row $i$ are outside $A$. Interchange $A,B$ for the same conclusion.

Choose a row $i$ meeting $S$ for which the **other** two rows together have at least five labels in each of $A,B$. Such a choice always exists. Start with any row meeting $S$. If it fails, say in $A$, each other row has exactly two labels in $A$ and at least three in $B$. Row $i$ has at least three in $A$. At least one of the other rows meets $S$, since otherwise they would have at least four each in $B$, making at least ten there with row $i$. Switch to such a row. The two rows now left have at least $3+2$ in $A$ and at least $2+3$ in $B$, as desired.

Let $s$ be the unique label of row $i$ in $S$. The daughter of that row **not** containing $s$ has at least three labels in $A\cup B$, hence two in one column, say $B$. Cut at row $i$ and column $A$. On the row side the pair from $B$ against $s$ is a common rooted triple, since the opponent first splits $B$ from $S$ there. On the other side use the two other rows as colours in $A$. The choice of $i$ gives the lemma's hypotheses. This last agreement completes the proof of $n(6)\le 19$.

## 2. Reduction for the lower bound

Taking restrictions twice on nested label sets gives the smaller restriction directly. Indeed, the paths between retained leaves are unchanged except for contracting paths with no retained branching. In particular, any universal host on fewer than 18 leaves could be extended to order 18 by repeatedly subdividing an edge to attach a new leaf. Restrict an arbitrary opponent back to the old labels and use the old guarantee. Orders below six cannot qualify anyway.

It therefore suffices to exhibit an avoiding opponent for each unlabelled shape at order 18. Any labelling is then handled by transporting both trees along the same bijection. The file `pairs18.txt` does this. Each line consists of two words. At the top level parentheses enclose three consecutive branches, at every lower internal vertex two. Host leaves are x, labelled a through r in reading order. Opponent leaves carry these letters explicitly. Parentheses merely specify how to build the graph, without distinguishing a root in the resulting tree.

## 3. Checking the lower certificate

Here are two independent reductions of the finite assertion. Neither assumes that a heuristic failure proves anything.

### 3.1 Labelled counting and distances

`check.py` parses both trees, validating the number and uniqueness of labels and the degree condition. For a rooted shape, encode a leaf by one fixed symbol and an internal vertex by the sorted, delimited sequence of its children's codes. Parsing recovers the multiset of child codes, so induction gives equality exactly for rooted isomorphism. The minimum over all internal roots identifies the unrooted shape. The verifier disallows repeated keys.

At each vertex multiply the orders of the child automorphism groups and the factorials of the multiplicities of identical child codes. This is the rooted group order. Indeed, for each permutation of equal-shaped children the identifications of their subtrees have exactly the indicated product of choices. Fix one minimizing root. Its possible images under an unrooted automorphism are exactly all the minimizing roots, each with a fibre of size the rooted group order. Thus summing the rooted group orders over minimizing roots gives the unrooted group order $g$.

Every shape represents $n!/g$ distinct labelled trees. An automorphism fixing every leaf fixes every leaf-to-leaf path pointwise and hence is the identity. The total number of distinct labelled trees is $(2n-5)!!$. At three leaves there is one, and every tree on $j$ leaves has $2j-3$ edges by the degree sum. Subdividing any edge and attaching the next label is inverted uniquely by deleting the label and suppressing the resulting degree-two vertex. The code tests exact equality of the summed orbit sizes to this total. At 18 the sum is $191898783962510625$. This proves coverage without assuming a published shape count.

For four leaves $i,j,k,x$, form the three sums
$$
 a=d(i,j)+d(k,x),\quad b=d(i,k)+d(j,x),\quad c=d(i,x)+d(j,k)
$$
of graph distances. In the minimal subtree the within-pair sum counts the four pendant lengths, while each other sum also counts the central path twice. Hence the two larger sums tie, and the two Booleans $a<b$ and $b<c$ identify the unique minimum. Different results force different quartet restrictions.

The verifier grows sorted subsets one leaf at a time with room left to reach six. Every quartet in a prefix is tested by the time its last label arrives. A mismatch persists as an obstruction in all supersets by composition of restriction. If a six-set agreed, the verifier would reach its entire prefix chain and reject. This only needs the implication from agreement to identical quartets. It accepts all 2,410 pairs.

### 3.2 Centred enumeration and crossing edges

Here is the interpretation of the independently replayed Lean proof. For a tree of order 18, move toward a component with more than nine leaves until none exists, as in Section 1. If a component now has nine leaves, cut its initial edge to get two rooted binary trees of nine leaves. Otherwise the three branches have at most eight leaves each.

Generate rooted shapes from a leaf by adjoining two smaller shapes of all possible positive sizes summing to the prescribed size, in nondecreasing order of size and then of a preorder code. A rooted tree with $j$ leaves needs at most $j$ levels, so nine levels suffice. Use all ordered-by-key pairs for the edge case and all ordered-by-key triples of sizes summing to 18 for the vertex case, comparing size before key. Number the leaves consecutively. Every centred shape has such a representation by sorting siblings. The formal coverage theorems allow arbitrary orderings and input leaf names.

Represent an unrooted tree by inserting a root on an edge. In the triple case the expression $(a,(b,c))$ inserts it on the edge toward $a$. Each non-root subtree gives a side of an edge cut. Including also the whole tree or both orientations of the root cut does no harm. If some six-set meets all four cells of the intersection of two bipartitions, one from each tree, choose a label in each cell. The resulting quartet is split by rows in one tree and by columns in the other. It disagrees. Thus covering every six-set by such a crossing proves avoidance.

The Lean check packs these tests into bit masks. Each bit is indexed by a six-set and the proof gives every six-set an address. For each pair of cuts it takes the bitwise intersection of the four masks of sets meeting the individual cells, then takes the union over pairs of cuts. The result must be all ones. See [the formal correspondence](lean/faithfulness.md) for the checked statements. Thus the 18-leaf list also passes a second test with a different means of detecting disagreements.

Together with Section 1, this proves
$$
                         \boxed{n(6)=19}.
$$

## 4. Supplementary classification at the first order

Exactly eight unlabelled 19-leaf shapes are universal for six-leaf agreement. These are exactly the rows marked `*` in `class19.txt`. The other 5,090 rows supply opponents in the same syntax as at order 18, now using a through s. The orbit sum over the whole list is $6332659870762850625$. The tests of Section 3.1 apply unchanged, with the negative test applied only to the unstarred rows. We now prove why the separate positive checker `positive.cpp` suffices. The classification is independent of the argument for the value of $n(6)$.

### 4.1 Facts about rooted triples

Work with one proposed host. A direction $H$ is a side of an edge cut of the host with both sides of size at least three. Write $\bar H$ for the opposite direction. The side is viewed from the cut, so each fork inside has two outgoing subtrees with leaf sets $X,Y$. At a host vertex the three incident components have sets $X,Y,Z$ in some order. Using $X,Y$ as outgoing sets is valid inside $H$ exactly when $X\cup Y\subseteq H$. In fact $X\cup Y$ is the side of the edge from the vertex toward $Z$ containing the vertex. Nested sides have consistent orientation away from the containing cut, as is also seen by following the path from that cut to the vertex.

For a side $S$ of a putative opponent edge, a flag $H$ means there is a common rooted triple on labels in $H\cap S$. This property concerns the roots looking in from the two cuts. A triple in a descendant branch is still a rooted triple of its ancestors since the separating fork stays the same. Use the following sets of flags.

* $F(S)$ includes $H$ if some fork $X,Y$ inside $H$ has at least two labels of $S$ in each child and at least five there altogether. The two-colour lemma guarantees the flag for **any** rooted opponent on $S$.
* $P(A,B)$ includes $H$ if, for some such fork, there are at least two labels in $X\cap A$ and one in $Y\cap B$, or one in $X\cap A$ and two in $Y\cap B$, allowing $A,B$ to be exchanged. If the opponent has a fork into $A,B$, this gives the flag on that side by using the pair against the single label.

If flags on opposite sides of an opponent edge include $H,\bar H$ respectively, Section 1 gives an agreement. In applying this rule, any known flag of a descendant on either side can be used. Independently, a vertex separating $A,B,C$ gives an agreement if some host vertex separates three components which can be matched to $A,B,C$ with at least two labels in each matched intersection. Call this the three-pair test.

### 4.2 Invariant and recurrence

Compute entries for every nonempty set $S$ of size at most nine. The invariant refers only to hypothetical **avoiding** opponents.

1. If `dead` is set, such an opponent cannot have an edge with side $S$.
2. Otherwise, whenever such a side occurs, every flag in $M(S)$ (field `must`) holds there.

A singleton starts with no flags. Write $C$ for the complement of $S$. If $F(S)$ and $F(C)$ have opposite flags, mark $S$ dead. For other nonsingletons consider all unordered nonempty bipartitions $S=A\sqcup B$. These give every possible first fork, since the other component at the fork is $C$. Ignore a partition if either child is dead or the three-pair test succeeds at $A,B,C$. Put
$$
 D=F(S)\cup M(A)\cup M(B)\cup P(A,B).
$$
Ignore the partition also if any of the following rows has opposite flags between its two columns.

| Flags on one side | Flags on the opposite side |
|---|---|
| $M(A)$ | $M(B)$ |
| $D$ | $F(C)$ |
| $M(A)$ | $P(B,C)$ |
| $M(B)$ | $P(A,C)$ |

Every exclusion is necessary for avoidance. For example, for the first row cut at $A$ and use $B$ as a descendant of the other side. For the third row the other side has first fork $B,C$. In the second row every member of $D$ holds for a realized partition, by the definitions and the induction hypothesis.

If no partition remains, mark $S$ dead. Otherwise intersect $D$ over the remaining partitions to give $M(S)$. In an avoiding opponent the actual partition would survive. Thus taking the intersection proves the invariant by induction, even if some retained partitions are impossible. It is safe to stop intersecting when the result reaches $F(S)$, present in every $D$.

Finally, at a centroid of the opponent, the three components $A,B,C$ have sizes at most nine. Try every such partition. Exclude a dead part or a successful three-pair test. For each choice of distinguished part $A$, exclude opposite flags between
$$
 M(A)\quad\text{and}\quad M(B)\cup M(C)\cup F(B\cup C)\cup P(B,C).
$$
This is again a cut at $A$. The checker finds no remaining partition for any of the eight proposed hosts. This suffices for universality. There is no claim that passing the local tests constructs an opponent.

### 4.3 Implementation details of the classification

The checker numbers the leaves in traversal order. Each internal vertex supplies a partition into three sets. For the rooted input syntax below the top vertex these are the two child sets and their complement. The shorter side of each eligible cut has size three through nine and appears at its opposite endpoint as one incident component. Its two orientations are assigned consecutive bit positions, so interchanging adjacent bits implements opposition. The checker guards all fixed-width flag and permutation bounds. It records all eligible ordered host forks and all six permutations of each possible three-pair vertex. The first two columns of a fork can be interchanged implicitly by the symmetric tests.

Proper submasks of a positive mask are numerically smaller. In the recurrence the lowest set bit breaks the symmetry of the two children. At the centroid the part containing the highest bit is called $A$, and $B>C$ in numerical mask order. The submasks $B$ are visited in decreasing order while $C$ increases. These conventions omit no partition. No host symmetries are assumed in this computation.

