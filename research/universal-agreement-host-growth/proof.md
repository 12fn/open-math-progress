# Agreement against a tree chosen second

**Main result.** The threshold in [Habib et al.](https://doi.org/10.1186/s12862-024-02309-z) satisfies
```math
\ln n(k)=\Theta\!\left(\frac{(\ln k)^2}{\ln\ln k}\right).
```
[Sections 2–4](#2-general-theorem-and-conventions) give the main proof. Section 1 is a separate result for caterpillars. Only the elementary monotone subsequence argument in §1.2 is needed again.

The two directions use the same distinction. A very long path can force a large **unrooted** agreement, even in reversed order. Grafting requires agreement with the correct **root**. In §3 the opponent uses reversed order to limit the rooted contribution of a path decomposition. In §4 the host uses long combs to force disjoint places in the opponent where rooted agreements can be grafted. Section 3 builds on the multiscale opponent of [The-Anh Vu-Le](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/habib2024.7-universal-five/docs/paper.tex), whose draft proves $`\liminf \ln n(k)/(\ln k\,\ln\ln k)\ge1`$ and $n(k)\le D(k-3,k-2)+2$ for Delannoy numbers $D$. Four ingredients come from that draft: decomposing the host along heavy paths, bounding a graft by the product of its transversal and block bounds, using a balanced index tree for blocks along one path, and placing the groups on a caterpillar. The new ingredients in §3 are the additive bound (1), which charges only one group at the unrooted rate, and the reversed order of the groups, which gives (2). The host in §4 is new.

All unrooted trees have distinct leaf labels, no other labels and degree three at internal vertices. For such a tree $T$, let $a(T)$ be the minimum over all binary opponents $U$ on these labels of the maximum number of labels on which they agree. Restrict by spanning and suppressing degree-two vertices. Isomorphisms preserve labels. Restrictions compose because suppressing paths preserves all remaining branching. In particular a larger agreement suffices for a smaller one. Write $n(k)$ for the least order with $a(T)\ge k$ for some $T$, and $c(k)$ for the same minimum with $T$ a caterpillar. Adding leaves anywhere preserves a guarantee, by restricting the opponent first. A caterpillar can be extended within that family.

## 1. The caterpillar rate

Put $s=1+\sqrt2$. We prove
```math
\ln c(k)=k\ln s+O(\ln k).
```
Here and throughout, logarithms without a subscript are natural. In particular $`n(k)\le C\,3^k`$ for an absolute constant $C$. This already improves the exponential base $3+2\sqrt2$ of Vu-Le's upper bound.

Order the labels of a caterpillar along its path, breaking ties at the end cherries. Equivalently take a path of internal vertices, attach one label to each vertex and an extra label to each endpoint. Restriction to four or more labels keeps their order and pairs the two labels at each end. All triples agree. In a rooted binary tree take restrictions with root at the lowest common ancestor (LCA), or the retained leaf for a singleton. An increasing run is a rooted comb peeling off the largest label first, then the next largest and so on down to a pair. A decreasing run peels off the smallest first. The empty set, singletons and pairs qualify for both. Runs are hereditary. Forgetting a run's root and suppressing it gives agreement with the ordered caterpillar.

If two disjoint pendant subtrees contain an increasing run and a decreasing run respectively, **all labels of the first smaller than all labels of the second**, the union agrees. Indeed, seen from the connecting path the first comb has its smallest pair at its far end, the second has its largest pair at its far end. Suppressing the intervening path joins the two combs in order. Singletons just attach to the other root. The same argument works for opposite sides of a cut. The two roots must face the connecting path.

### 1.1 Capacity of a rooted tree

Let $D(p,0)=D(0,q)=1$ and for positive $p,q$ let
```math
D(p,q)=D(p-1,q)+D(p,q-1)+D(p-1,q-1).
```
The largest number of leaves of a rooted tree of increasing and decreasing run sizes at most $p+1,q+1$ respectively is exactly $D(p,q)$.

For the upper bound we reproduce [Vu-Le's argument](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/habib2024.7-universal-five/docs/paper.tex). If either parameter vanishes even a pair is forbidden. Otherwise split at the first fork of a nonsingleton tree. If the extremes are separated, the maximum extends every increasing run in the minimum's child, and the minimum extends every decreasing run in the maximum's child. Induction bounds their sizes by the first two terms. If both extremes lie in one child, each extends the corresponding type of run in the other, giving the third term for that other child. Use any label there to divide the first child into smaller and larger labels. It extends increasing runs on the smaller labels and decreasing runs on the larger. Apply induction to both restrictions, allowing empty parts. This proves the bound.

For equality, on three consecutive intervals in order use optimal trees $A,B,C$ for $(p-1,q),(p-1,q-1),(p,q-1)$. Use the rooted tree $((A,C),B)$. At the inner fork, a crossing increasing run adds at most one leaf to an increasing run of $A$, and symmetrically for decreasing runs of $C$. At the outer fork a crossing increasing run either adds one leaf to a run of $B$ or adds a leaf of $B$ to a run contained in $A$. A decreasing run uses $C$ in place of $A$ in the second possibility. This follows from the extreme single leaf required at the first fork, with pairs automatic. The induction starts with singletons. Also $D(p,q)\le s^{p+q}$ by $2/s+1/s^2=1$.

### 1.2 Many pieces with the same attachment for both directions

Suppose $k\ge4$ and $U$ avoids agreement on $k$ labels with the ordered caterpillar of order $n$. Root $U$ by subdividing any edge. Its height is at most $H=(k-1)^2$. Indeed on a path of $h$ edges from the root to a leaf take one leaf off the path at each fork. Their order along the path gives a caterpillar on these $h$ leaves. A monotone subsequence of length $k$ gives agreement. With no such subsequence, the lengths of the longest increasing and decreasing subsequences ending at each position form distinct ordered pairs in $[k-1]^2$, by extending the appropriate subsequence.

Let $r=k$. If $n\ge 2rH$, put $m=\lfloor n/(2rH)\rfloor$. There are at least $r$ pairwise incomparable descendant subtrees of size at least $m$. To see this, in the tree of vertices with at least $m$ descendant leaves take its terminal vertices. If there are $b$ terminals, there are at most $bH$ nonterminals, by covering them by paths to the terminals. Each nonterminal loses at most one child of size below $m$ from this tree. Each terminal has size less than $2m$. Thus $n\le b(H+2)m\le 2bHm$, as needed.

Select $m$ leaves in each of $r$ such subtrees. Divide these $rm$ labels in order into $r$ consecutive sets of size $m$. Match subtrees to sets with at least $m/r^2$ selected labels in every matched cell. Indeed the count matrix has margins $m$. If some $j$ rows have fewer than $j$ neighbours among entries at least $m/r^2$, the other entries of these rows outside the neighbouring columns must carry at least $m$, impossible since there are at most $r^2$ of them. Hall's theorem applies.

In the matched cells in increasing set order let the two maximum run lengths be $P_i,Q_i$. By the joining observation,
```math
P_i+Q_{i+1}\le k-1\qquad (1\le i<r).
```
If $P_i+Q_i\ge k$ for every $i$, then $Q_i>Q_{i+1}$ for all $i$. This is impossible for $k$ positive integers at most $k-1$. So one cell has size at most $s^{k-3}$ by §1.1. Hence
```math
n < 2k(k-1)^2 (k^2 s^{k-3}+1).
```
This also covers $`n<2rH`$. Rounding up gives an upper bound on $c(k)$.

### 1.3 Opponents attaining the rate for caterpillars

Use the rooted construction of §1.1 and suppress the root to get an opponent. An agreement of size at least four in it has size at most $p+q+3$. In fact put the root of its rooted restriction back on the corresponding edge of the ordered caterpillar. On an internal edge the two children are an increasing and a decreasing run. On a pendant edge discard the single leaf on that side. The other child is rooted at the neighbour of that leaf and splits into two runs, towards the low and high ends respectively (a singleton is allowed at either end). Thus at most one extra leaf is needed. Agreement of size at most three already satisfies the bound.

For clarity about the exponential rate, sum $D(p,q)$ over $p+q=t$ to obtain $S_t$. The boundary values and recurrence give $S_0=1,S_1=2$ and $S_t=2S_{t-1}+S_{t-2}$ for $t\ge2$ (each boundary value comes from its sole predecessor). Hence $S_t\ge (2/s)s^t$ by induction. Take $t=k-4$ and maximize the summand. For large $k$ this gives
```math
c(k)>D(p,q)\ge \frac{2s^{k-5}}{k-3}.
```
All caterpillars of this size are the same up to relabelling. Together with §1.2 this proves the claimed rate. This last opponent alone gives no lower bound on $n(k)$.

## 2. General theorem and conventions

**Theorem.** For unrestricted binary unrooted hosts,
```math
\boxed{\displaystyle \ln n(k)=\Theta\!\left(\frac{(\ln k)^2}{\ln\ln k}\right).}
```
Thus $n(k)$ is superpolynomial and subexponential in $k$. Both bounds are constructive. Section 3 builds an opponent for **each** host. Section 4 fixes a host before seeing the opponent. No computational search is used.

We use rooted full binary trees with unordered children. A clade means all descendant leaves of a vertex, possibly a single leaf or the entire set. Rooted restriction contracts unary vertices, including any stem above the first fork. A rooted tree gives an unrooted one by forgetting and suppressing its root, with the obvious conventions for one or two leaves. This operation commutes with restriction since both versions keep exactly the same branching on the spanning paths after the root is forgotten. Conversely subdividing any edge supplies a root. Write $R(T,U)$ and $A(T,U)$ for the largest rooted and unrooted agreement sizes respectively for two rooted trees on the same labels. Both agreements pass to subsets, and $R\le A$.

We graft rooted trees onto an index tree by replacing each leaf by the corresponding rooted tree. On selecting labels in several grafts the rooted restriction is the corresponding grafting of restrictions, using just the indices met. Indeed the branching between indices is exactly that of the index restriction, and each graft is seen from its original root. For one index the statement reduces to ordinary restriction. A transversal chooses at most one label per graft. These facts also apply to pairwise incomparable descendant subtrees in an arbitrary rooted tree, by restricting first to their union. They explain why rooted agreements can be added when the corresponding indices agree.

## 3. Opponent for an arbitrary host

### 3.1 The cost of changing the root

Suppose $U$ is grafted on a partition into groups $G$ and $T$ is arbitrary. Suppose every agreeing transversal has size at most $r$ in the rooted sense and at most $a$ in the unrooted sense. Write $`R_*,A_*`$ for upper bounds on the respective agreement sizes within each group, comparing $T|_G$ with the graft on $G$. Then
```math
R(T,U)\le rR_*,\qquad A(T,U)\le A_*+(a-1)R_* .\qquad\text{(1)}
```
Here $r,a\ge1$. Selecting one representative of each touched group bounds their number, and the rooted bound follows by heredity.

For the second inequality consider a common unrooted restriction touching at least two groups. In this tree each touched group is pendant, with the rooting on its labels in $U$ given by looking in from the rest. For any group with at least two selected leaves, its spanning subtree is disjoint from the spanning subtrees for all other groups, by the graft structure. Insert the root of the rooted restriction of $T$ on its edge in the common unrooted tree. At most one such spanning subtree can contain that root. For every other nonsingleton group the direction of entry into its spanning subtree is the unique direction from the rest of the tree, so its rooted restriction agrees. Singletons agree automatically. If only one group is touched, the bound follows from $`A_*`$. In particular (1) does **not** require the groups to be clades in $T$.

### 3.2 One step

Fix an arbitrary rooted host on $n\ge 3$ leaves, put $L=\lceil\log_2 n\rceil$, and choose a positive integer $t$. Write $B=2^t$. Throughout the recursion we use the same $L,t$. Work at a clade of size $N>1$. Put
```math
m=\max(1,\lfloor N/B\rfloor).
```
Call vertices with more than $m$ descendant leaves large. They form a rooted subtree. At each large vertex follow a child of greatest size if it is large, breaking ties in a fixed way. This partitions the large vertices into paths. Each path begins at the root of the clade or at the unfollowed large child of a fork. It ends at a vertex with no large child. Hence the number of paths equals the number of terminals of the large subtree. The terminals’ descendant sets are disjoint, each of size $>N/B$, so there are at most $B$ paths.

Each child just outside the large subtree defines a **block** of at most $m$ leaves below it. These disjoint blocks partition the labels, as each route to a leaf exits the large subtree exactly once. Combine all blocks hanging from a given path into one **group**, with at least the two blocks at the terminal vertex. The block indices on this path are in comb order, reading from its top down to its end, breaking a last tie arbitrarily. Any transversal of these blocks induces a rooted comb in the host. Recursively construct the opponent on each block. Within each group graft these opponents onto a binary index tree of height at most $L$ (split as evenly as possible). Thus a rooted or unrooted agreeing transversal within a group has size at most
```math
J=2L+2.
```
Indeed an unrooted caterpillar on $j\ge 3$ leaves has diameter $j-1$, and suppression and restriction cannot increase distances in the index tree of diameter at most $2L$. The small cases also satisfy the estimate.

Now order the groups as follows. Inside one path, the unfollowed **large** children start new paths. List the groups below these children recursively, in *reverse* order of attachment along the current path, keeping each child's list together. Then list the group of the current path. At the top use a rooted comb peeling off the groups in this order, grafting the group opponents. A last pair may be in either order.

The unrooted bound for transversals of the groups at this top step is $B$ by counting groups. The **rooted** transversal bound is only
```math
F=2t+1.\qquad\text{(2)}
```
To verify it, consider a rooted agreeing transversal and one path with its descendants. At most two unfollowed large children along it can have selected descendants. Three would yield a triple with the topmost one peeled first in the host and the bottommost one peeled first in the opponent. Also at most one such child can have two or more selected descendants. Two such children would give two disjoint nonsingleton clades in a rooted comb, whose nonsingleton clades are nested. Apart from the child contributing most, this leaves at most one other label in child lists and one from the current path's own group. Descend to the most populated child whenever there is one. Each descent takes us to a clade with at most half the leaf count at the start of the current path, since we descend to an unfollowed child. After $t$ descents the size would be at most $N/2^t$, impossible for a large vertex. At the last path at most one label remains. There are at most $t-1$ descents, so in fact at most $2t-1$ labels occur. This proves (2), including the case in which some groups are missed by the transversal.

### 3.3 Accumulating the bounds

Let $j$ be the remaining number of steps allowed, so that $N\le B^j$. Each block has size at most $B^{j-1}$ for $j\ge1$. Set
```math
P=FJ,\qquad Q=BJ .
```
For all such clades the constructed opponent satisfies
```math
R\le P^j,\qquad A\le 1+Q\sum_{i=0}^{j-1}P^i .\qquad\text{(3)}
```
The singleton base case is immediate. Use (1) within the groups, then again on the top comb. Given child bounds $`R_*,A_*`$ the group bounds are $`JR_*, A_*+(J-1)R_*`$. Thus the new bounds are $`PR_*`$ and $`A_*+(BJ-1)R_*`$, proving (3). The expensive factor $B$ occurs additively against the previous **rooted** bound. Multiplying the unrooted bounds at all levels would lose the gain.

Start by rooting any proposed host at any edge, and finally forget the opponent root. For $L\ge2$ take
```math
t=\left\lceil\sqrt{\tfrac32 L\log_2 L}\right\rceil,
\qquad j=\lceil L/t\rceil .
```
Then $n\le B^j$. The sum in (3) is at most $P^j-1$, since $P\ge2$. Thus $a(T)\le QP^j$. We have
```math
\log_2 Q=t+O(\log_2 L),\qquad
\log_2 P=(3/2+o(1))\log_2 L
```
since $J=2L+2$ and $F=2t+1$. Substitution gives
```math
\log_2 a(T)\le (\sqrt{6}+o(1))\sqrt{L\log_2 L}.
```
Both sides can be multiplied by $\ln 2$. Since $L=(1+o(1))\ln n/\ln 2$ and $\log_2 L=(1+o(1))\ln\ln n/\ln 2$, the coefficient in natural logarithms is unchanged.

In particular take $n=n(k)$, so $n\ge k$ and some $T$ has $a(T)\ge k$. Put $x=\ln k$, $y=\ln n$. We have $x^2\le(6+o(1))y\ln y$. If $y\ge x^2$ then $y\ln x/x^2\ge \ln x$. Otherwise $\ln y\le 2\ln x$. Hence
```math
\liminf_{k\to\infty}\frac{\ln n(k)\,\ln\ln k}{(\ln k)^2}\ge\frac1{12}.\qquad\text{(3a)}
```

## 4. Hosts forcing large agreement

### 4.1 Agreement with a short rooted tree

If $S,V$ are rooted trees on $m$ common labels and $S$ has height at most $t\ge1$, then
```math
m\le (4t)^{R(S,V)-1}.\qquad\text{(4)}
```
For $m>1$, follow a larger child in $S$ until reaching size at most $m/2$. At most $t$ steps have shed at least $m/2$ labels in total. At one fork the smaller child has at least $m/(2t)$ leaves, and so does the larger. Restrict $V$ to the leaves below this fork and split it at its root. In the $2\times2$ intersection matrix find opposite nonempty cells, one of size at least $m/(4t)$. If $t=1$ then $m=2$ and (4) is immediate. Let $t\ge2$. The clade below this fork has more than $m/2$ leaves, since the walk had not yet reached size $m/2$. So a largest cell has more than $m/8\ge m/(4t)$ leaves. Take such a cell. If its opposite is empty, the two other cells are nonempty by the margins, and the one in the other row contains that entire row of size at least $m/(2t)$. Use a rooted agreement in the large chosen cell and one leaf opposite it. These join at the two forks. If the chosen cell has size $m'$ and rooted maximum $R'$, then $`m'<m`$ and $R'\le R(S,V)-1$. Induction from $m=1$ gives $m\le 4t m'\le (4t)^{R'}\le(4t)^{R(S,V)-1}$, proving (4).

### 4.2 The host and the path obstruction

Take an integer $t\ge 2^{18}$, and set
```math
K=2^t,\qquad W=K^4,\qquad b=\left\lfloor\left(\frac{t}{4\log_2(4t)}\right)^{1/9}\right\rfloor .
```
In particular $b\ge2$, because $t/(4\log_2(4t))$ exceeds $2^9$ at $2^{18}$ and increases thereafter (differentiate). Define $T_0$ to be one leaf. For $T_d$, $d\ge1$, take a complete binary tree of height $t$ on $K$ indices called **rows**. At each row graft a rooted comb on $W$ positions in order, and at every position graft a copy of $T_{d-1}$ with distinct labels. Thus $|T_d|=(KW)^d$. A **cell** is one copy in one row at one position.

Fix any nonempty label subset $X$ of $T_d$ and a rooted binary tree $V$ on $X$. Suppose
```math
A(T_d|_X,V)<K .\qquad\text{(5)}
```
In any fixed row and along any downward path in $V$, consider subtrees hanging off the path, one at each step (the sibling of the next vertex). Form a bipartite graph between these subtrees and the $W$ positions, with an edge for a label in their intersection in that row. Every matching has size at most $(K-1)^2$. Otherwise read distinct matched positions along the path. As in §1.2 a monotone subsequence of length $K$ gives, by one label per matched edge, two identical unrooted caterpillars. In the host this follows by restricting to the single row and one representative per chosen position. In the opponent the chosen representatives branch off the same path at distinct steps. The possible reversal of path order is harmless for this unrooted conclusion. This contradicts (5).

### 4.3 Extracting many usable rows

For $`d\ge1`$ write $`N=|T_{d-1}|`$ and $`\rho=|X|/(KWN)`$. A cell's density is the fraction of its $`N`$ labels in $`X`$. Suppose (5) holds and **every cell has density less than $`\sqrt K\rho`$**. Then there exist at least $`\sqrt K/2`$ distinct rows with pairwise incomparable subtrees in $`V`$, one for each row, such that each subtree contains at least $`\rho N/K^4`$ labels in some one cell of its assigned row.

Indeed call a row eligible if its count in $X$ is at least $\rho WN/2$. The remaining rows together contribute at most half the total, and each row contributes at most $\sqrt K\rho WN$. Hence at least $\sqrt K/2$ rows are eligible. We can assign them all. Put
```math
D=\rho WN/(16 K^3).
```
A candidate for a given eligible row $i$ is an inclusion-minimal clade of $V$ containing at least $D$ labels of $i$. Candidates exist since the root suffices, and they are disjoint within the row, since clades are nested or disjoint. Each contains fewer than $2D$ labels of $i$. Both children must be below threshold. In fact no leaf is a candidate. Some cell is nonempty, so $\sqrt K\rho N>1$ and $D>\sqrt K/16>1$.

Suppose row $i$ has fewer than $K$ candidates. The candidates account for at most $2KD$ labels of $i$. Outside them, all remaining leaves are in subtrees branching off the union of paths from the root to the candidate vertices. Each such subtree has fewer than $D$ labels of $i$, or it would contain another candidate. Attribute it to one path from which it hangs. This uses at most $K$ paths.

On each path apply §4.2 to the attributed subtrees and row $i$. The endpoints of a maximal matching cover all edges, since an uncovered edge could be added. There are at most $K^2$ endpoints on each side. A subtree endpoint accounts for at most $D$ labels and a position endpoint for at most $\sqrt K\rho N$. Thus the total count for $i$ is at most
```math
2KD+K^3(D+\sqrt K\rho N)
=\rho WN\left(\frac1{8K^2}+\frac1{16}+K^{-1/2}\right)
<\rho WN/2,
```
a contradiction.

Each eligible row therefore has at least $K$ candidates. Pick a smallest candidate among all remaining rows and assign it to its row. Remove that row and all candidates meeting the chosen one. Every candidate removed in another row contains the chosen clade, by minimal size and nesting. Hence at most one candidate is lost per other row. The number of candidates left in each remaining row stays at least the number of remaining rows. Iteration assigns disjoint clades to all eligible rows. Finally in each assigned subtree at least one position contributes at least $D/W\ge\rho N/K^4$, since $K\ge16$. This proves the extraction assertion.

### 4.4 Density induction

For every integer $h\ge0$, whenever $\rho=|X|/|T_d|\ge K^{-h/2}$ and (5) holds, we claim
```math
b^h R(T_d|_X,V)\ge b^d .\qquad\text{(6)}
```
For $d=0$ this holds trivially. All restrictions to a nonempty subset of a cell inherit (5), with that copy of $T_{d-1}$ as host. We induct on $d$ for all $h$ simultaneously.

If some cell has density at least $\sqrt K\rho$, then $h\ge1$ since density cannot exceed one. Keep that cell alone. Its density is at least $K^{-(h-1)/2}$, so the induction hypothesis with $h-1$ gives (6) by multiplying both sides by $b$. This step makes no demand for branching.

Otherwise use §4.3. In each assigned subtree retain only the labels of the chosen cell in it. The resulting density inside the copy of $T_{d-1}$ is at least $\rho/K^4\ge K^{-(h+8)/2}$. Each yields a rooted agreement of size at least $b^{d-1}/b^{h+8}$ by induction. To combine these, take one representative per chosen row and compare the two induced rooted trees on the row indices. The host index tree has height at most $t$, and there are at least $2^{t/2-1}$ indices. By (4) they have a rooted agreement on at least
```math
1+\frac{t/2-1}{\log_2(4t)}\ \ge\ \frac{t}{4\log_2(4t)}\ \ge\ b^9
```
rows. Here $t/2-1\ge t/4$. Within each of the selected rows only one position is used. In $V$ the assigned vertices are incomparable. Thus both rooted restrictions are graftings on the agreeing index set, and the inner agreements join with their correct orientations by §2. Their total size is at least $b^9 b^{d-1}/b^{h+8}=b^d/b^h$. This proves (6).

Take $X$ to be the full set, $h=0$, and $d=\lceil t/\log_2 b\rceil$. Root any opponent at an arbitrary edge. If (5) held, (6) would give $R\ge b^d\ge K$, impossible. Suppressing the host root therefore gives a $K$-universal unrooted tree. For general sufficiently large $k$ choose $t=\lceil\log_2 k\rceil$. Then $K\ge k$, and an agreement on $K$ labels contains one on $k$ labels, so $n(k)\le|T_d|$. We have $\ln b=(1/9+o(1))\ln t$ since the quantity being rounded down tends to infinity and $\ln\log_2(4t)=o(\ln t)$. Consequently
```math
\ln n(k)\le 5td\ln 2
=(45+o(1))\frac{(t\ln 2)^2}{\ln t}
=(45+o(1))\frac{(\ln k)^2}{\ln\ln k}.
```
Combining with (3a) proves the theorem. The constants $1/12$ and $45$ are bounds on the lower and upper limits respectively. A [later page](../universal-agreement-host-leading-constant/proof.md) proves that the ratio converges to $`1/2`$.

## 5. Limits and verification

The order theorem and the caterpillar rate are proved above. The leading constant for the unrestricted threshold is found on the [later page](../universal-agreement-host-leading-constant/proof.md).

**Two failed shortcuts.** Simply multiplying guarantees under substitution fails even for two groups of two. On groups $`\{a,b\}`$ and $`\{c,d\}`$ every transversal of size two agrees and both groups agree internally. The host quartet $ab|cd$ and opponent $ac|bd$ still have maximum agreement three. Section 4.3 enforces the missing disjoint placement. Nor can a large unrooted agreement be used as a rooted one at a constant loss in general. Root the same caterpillar at the two opposite end leaves by subdividing their incident edges. Every three labels have opposite choices of the first singleton, so the rooted maximum is two. This is why (1) distinguishes the two kinds of agreement.

**Verification.** [Lean checks](lean/README.md) cover the exceptional group argument, the reverse order estimate, the short-tree lemma, the row selection and matching estimates, the numerical threshold in §4.3 and the two inductive bounds. The graph interpretation, parts of the constructions and the asymptotic estimates are on paper.
