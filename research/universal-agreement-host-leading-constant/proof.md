# The leading constant for universal agreement hosts

**Theorem.** For each $k$, let $n(k)$ be the least number of leaves in a labelled unrooted binary tree which shares an agreement on at least $k$ labels with every such tree on the same labels. Then
```math
\lim_{k\to\infty}\frac{\ln n(k)\,\ln\ln k}{(\ln k)^2}=\frac12 .
```

The problem is due to [Habib, Roy, Hasan, Rahman and Bayzid](https://doi.org/10.1186/s12862-024-02309-z). [The-Anh Vu-Le](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/habib2024.7-universal-five/docs/paper.tex) obtained superpolynomial growth, a rooted run bound and an exponential upper bound. We build on their grafting method and on our [earlier proof of the growth order](../universal-agreement-host-growth/proof.md), which used their heavy path decomposition. From the earlier proof we take the reversed order of the groups, the bound that charges only one group at the unrooted rate, and the host that alternates balanced trees and combs. That proof gave lower and upper limits between $`1/12`$ and $`45`$. The arguments needed here are given in full. Appendix A gives a simpler host with the weaker constant $`6+4\sqrt2`$.

The common scale in the two constructions is easiest to see with $t=\log_2 K$. The opponent spends a fraction of an unrooted budget of $K$ at each level. If the previous rooted bound is $F^{i-1}$, it can afford roughly $K/F^{i-1}$ groups up to polynomial factors in $t$. For the host, we force disjoint placements by taking combs a little longer than $K/b^i$ at most levels. Both $\log F$ and $\log b$ can be made asymptotic to $\log t$. In both directions the main sum is an arithmetic progression descending from $t$ to zero in about $t/\log t$ steps. This gives the factor $1/2$.

All unqualified logs in the proof are base two. We use $K=2^t$ with $t$ a large integer. The normalized ratio using $\log n(k)\log\log k/(\log k)^2$ differs from the stated one by a factor tending to one. It suffices to work on this sequence, since $n(k)$ is nondecreasing and the normalizing scales for successive $t$ have ratio tending to one.

## 1. Conventions and elementary facts

The leaves have distinct labels, internal vertices have none. Unrooted internal degrees are three. Rooted trees have two unordered children at every internal vertex. Restrict to a nonempty label set by spanning and suppressing degree-two vertices in the unrooted case. In the rooted case take the lowest common ancestor as root, suppressing unary vertices. Singletons are allowed. Agreement means isomorphism fixing the labels, and also the root in the rooted case. On two rooted trees write $R$ for the maximum size of a rooted agreement and $A$ for the maximum after forgetting and suppressing the two roots. For an empty comparison put both scores zero. One can supply a root to an unrooted tree by subdividing an edge. Restrictions compose and forgetting commutes with restriction, since the same branch points survive on the spanning paths. Thus both scores are monotone under enlargement of the label set, and $R\le A$.

Grafting replaces each index leaf by a rooted tree on its own labels. On restriction the remaining indices carry exactly the restricted grafts, with the index tree itself restricted to indices met. This follows by following the paths from the root to the retained leaves. The same holds after restricting to a union of incomparable clades (leaf sets below vertices). In particular, rooted agreements in separate grafts add if their indices agree rootedly. If the index restrictions agree only unrootedly, we still get the sum as an **unrooted** agreement, provided the inner ones are rooted. Indeed suppression of the index root just joins its two directions, with the grafts still viewed from outside. With two indices it joins the two graft roots directly. A single graft needs no index argument.

A rooted comb on an ordered list peels off singletons in that order until the final pair. Its restrictions preserve the order up to that last tie. Reversal gives the same unrooted tree, by reading the spine backwards (also true for at most three leaves).

### 1.1 The exceptional group bound

We use the inequality of [§3.1 of the earlier proof](../universal-agreement-host-growth/proof.md#31-the-cost-of-changing-the-root). Let the opponent be grafted on $h$ groups, with an arbitrary rooted host. Suppose the rooted agreement size on a transversal (at most one per group) is at most $f$. Within each group suppose the two scores are bounded by $r,u$, respectively. Then
```math
R\le fr,\qquad A\le u+(h-1)r.\qquad\text{(1)}
```
The rooted assertion follows by restriction to representatives and to individual groups. For an unrooted agreement meeting at least two groups, each group is pendant in the common restriction by the opponent grafting. The spans of its nonsingleton groups are pairwise disjoint. Insert the root of the host restriction on the corresponding edge of this unrooted tree. At most one span can contain that point. For each other span the host root approaches it from the unique outside direction, giving exactly the rooting seen from the rest in the opponent. Thus its selected labels agree rootedly. Singleton groups agree automatically and at most one group needs the $u$ bound. An agreement in just one group also satisfies (1). The groups need not be clades in the host.

### 1.2 Short trees and simultaneous selection

We use [inequality (4) of the earlier proof](../universal-agreement-host-growth/proof.md#41-agreement-with-a-short-rooted-tree). If a rooted host of height at most $H\ge1$ and any rooted opponent share $m\ge1$ labels, restricting both to them gives
```math
m\le(4H)^{R-1}.\qquad\text{(2)}
```
For $m>1$ follow larger children in the restricted host until at most half the labels remain. Some fork shed at least $m/(2H)$ labels, so both its children have at least that many. Restrict the opponent to this fork's clade and split at its root. In the two-by-two intersection table both rows and both columns are nonempty. A largest cell has more than $m/8$ labels since the clade still had more than $m/2$. For $H\ge2$ this suffices for $m/(4H)$, and $H=1$ is immediate with $m=2$. If its opposite is empty, the other two cells are both nonempty and the one in the other row contains that whole row. Thus some cell of size $m'\ge m/(4H)$ has a nonempty opposite. Its rooted agreement extends by one opposite leaf at the two forks. Since $`m'<m`$, induction from $m=1$ proves (2).

We also use the selection argument of [§4.3 of the earlier proof](../universal-agreement-host-growth/proof.md#43-extracting-many-usable-rows). If each of $C$ rows offers at least $C$ pairwise disjoint nonempty clades of a common rooted tree, there is a disjoint choice of one per row. Pick a smallest clade among all offers, delete its row and delete all offers intersecting it. Each intersecting offer contains the chosen one by nesting and minimal size, so every other row loses at most one. Iterate.

## 2. Lower bound on the number of leaves

### 2.1 One step with consecutive groups

Let $B\ge2,m\ge1$ be integers. Given a rooted host of size $N\le Bm$, we can partition into at most $B$ groups of size at most $m$ and order them so that a rooted comb on the groups admits only rooted agreeing transversals of size at most $2+\lceil\log B\rceil$.

At each fork order the smaller child first, breaking equal-size ties arbitrarily. List the leaves recursively in this order, so that each clade is an interval. Cut the list into consecutive groups of $m$ leaves, except possibly a shorter last group. Put the groups on the opponent comb in **reverse** order.

Fix any rooted agreeing transversal. At a fork where both children are met, the second child can contain only one selected leaf. Indeed a triple of one in the first and two in the second peels off the first-child leaf in the host. The three groups are distinct, and both second-child leaves come later in the list than the first-child leaf. Thus the opponent comb peels off a second-child leaf, a contradiction.

In any clade containing more than two selected leaves, go to their lowest common ancestor and then to its first child. This keeps all but one of the selected leaves in the clade and at least halves the clade size. After at most $\lceil\log B\rceil$ such descents we either stopped with at most two selected leaves or reached a clade of size at most $m$. An interval of length at most $m$ meets at most two groups, so in the latter case we also have at most two selected leaves. This proves the bound. Cutting the whole list at once avoids the extra factor that §3 of the earlier proof paid for the blocks along one path.

### 2.2 Varying the scale

Set
```math
F=t+2,\qquad D=\left\lfloor\frac{t-3\log t}{\log F}\right\rfloor,\qquad
B_i=\left\lfloor\frac{K}{2D F^{i-1}}\right\rfloor,\qquad
N_0=1,\quad N_i=B_iN_{i-1}\quad(1\le i\le D).
```
Here $D\sim t/\log t$, $F^D\le K/t^3$, so all $B_i$ are at least two for large $t$ and at most $K$.

Any rooted host on at most $N_i$ labels admits a rooted opponent with
```math
R\le F^i,\qquad A\le 1+iK/(2D).
```
Start with one leaf. At step $i$ use §2.1 with $m=N_{i-1}, B=B_i$ and graft the inductive opponents for the host restrictions to the groups. The transversal bound is at most $F$ since $B_i\le 2^t$. By (1) the unrooted increment is at most $B_i F^{i-1}\le K/(2D)$. This proves both assertions even when there is only one group.

At $i=D$ the unrooted bound is below $K$. Rooting any proposed host and forgetting the constructed opponent root now gives $n(K)>N_D$. Rounding each $B_i$ down loses at most one bit. Thus
```math
\log N_D=D(t-\log(2D))-\frac{D(D-1)}{2}\log F+O(D)
=\left(\frac12+o(1)\right)\frac{t^2}{\log t}.\qquad\text{(3)}
```


## 3. Counting positions along paths

A partition used below is fixed in an **ambient** rooted opponent $V$. Mark between one and $C$ distinct leaves. Use as parts the marked singletons together with the maximal clades containing no mark. These partition all leaves. Each unmarked part hangs off a path to a mark, since its parent has a mark below the other child. Assign it to any such path and assign each singleton mark to its own path. On each path order assigned parts by depth of attachment, putting the marked leaf last. One representative per selected part on that path thus induces a rooted comb in this order. The parts are clades, so we may also graft onto this comb. We keep the partition and the assignments fixed when restricting to smaller sets of labels.

We need the following elementary refinement of the monotone subsequence argument. Consider a relation between positions and parts on **one** path, both linearly ordered. In a chain take strictly increasing positions and strictly increasing (respectively strictly decreasing) parts. Suppose the two maximum lengths are at most $p,q$, positive reals. Then
```math
\#\{\text{positions incident to more than }p\text{ parts}\}\le pq.\qquad\text{(4)}
```
Give each edge its longest increasing chain length ending there, an integer from $1$ to $\lfloor p\rfloor$. Among edges of one color, all parts at an earlier position are weakly later than all parts at a later position. At positions with two or more edges of this color the largest such parts therefore strictly decrease. There are at most $\lfloor q\rfloor$ such positions per color. More than $p$ edges at a position force a repeated color, proving (4). Over the whole partition, at most $Cpq$ positions have more than $Cp$ incident parts, by the union bound.

Consider a row in the host consisting of an ordered comb of positions, with rooted trees grafted at the positions. For a fixed set of retained labels, join a position to a part if the labels in their intersection support a **rooted** agreement of size at least $z>0$. An increasing chain of length $l$ yields $R\ge lz$ on the ambient comparison, and a decreasing chain yields $A\ge lz$. Indeed restrict to the chosen inner agreements. In the host they graft onto the position comb and in $V$ onto the path comb. The orders coincide for an increasing chain and are opposite for a decreasing one. The claims follow from §1. This is the only conversion involving reversal in the host proof. In particular $p$ may use a much smaller bound for $R$ than the bound for $A$ used in $q$.

## 4. Construction and density assertion

The host alternates a short tree on many rows with a long comb in each row. To add large rooted agreements across rows, we need their labels in separate opponent clades. Suppose one row has very few disjoint clades that each retain enough labels of some one position. Marking a leaf in each minimal such clade forces every part of §3 to hold little of any position. The main issue is that one position might be split over arbitrarily many parts. We count only the parts supporting a substantial rooted agreement there. By (4) some well-populated position has few of these parts. Removing them leaves many labels but a small rooted score in every part, so we can repeat the argument one level lower. At occasional levels we can afford to count **all** nonempty intersections. At those levels, avoiding a contradiction forces the retained labels to concentrate in a denser cell. This cannot happen too many times in succession.

Fix $`0<\eta<1/100`$, set $a=\eta^4$, and take $t$ sufficiently large depending only on $\eta$. Put
```math
b=\lfloor t^{1-2\eta}\rfloor,\qquad d=\left\lceil\frac{t}{\log b}\right\rceil,\qquad
\delta=\frac{\log b}{\eta t},\qquad G=K^\eta,\qquad
H=\lceil2\eta t\rceil,\quad M=2^H,\quad C=\lceil K^{a/8}\rceil .
```
In particular $G^\delta=b$, $`K\le b^d<Kb`$, $d=o(t)$ and $d\to\infty$.

Use periods of $s=\lceil\eta d\rceil$ levels, with the first $w=\lceil 3ad/\eta\rceil$ levels in each period called wide. Thus levels $ms+1,\ldots,ms+w$ in $[1,d]$ are wide for $m\ge0$. We have $`w<s`$ and $w/s\to3\eta^2$. Set
```math
W_j=\begin{cases}
K^4 & j\text{ wide},\\
\lceil K^{1+10\eta}/b^j\rceil &\text{otherwise}.
\end{cases}\qquad\text{(5)}
```
Every width is at least $K^{1+10\eta}/b^j$. Let $T_0$ be one leaf. Build $T_j$ using a complete binary tree of height $H$ indexing $M$ rows. Each row is a rooted comb of width $W_j$, and each position carries a separate copy of $T_{j-1}$, called a cell. All labels are distinct.

For any nonempty subset $X$ of a copy of $T_i$, write $\rho=|X|/|T_i|$. Compare the restriction with an arbitrary rooted binary opponent on $X$. We claim
```math
\rho\ge K^{-a(d-i)},\quad A<K
\quad\Longrightarrow\quad R\ge b^i\rho^\delta .
\qquad\text{(6)}
```
The density condition leaves room to lose a factor $K^a$ per descent. Wide levels will also let us use single labels to count incidences, after enough descents to pay for that step.

We prove (6) by strong induction, the case $i=0$ being immediate. Fix $i>0$ and a counterexample, and call its opponent $V$. Hence throughout all restrictions
```math
A<K,\qquad R<b^i\rho^\delta .\qquad\text{(7)}
```
If a cell has density at least $G\rho$, the induction hypothesis inside it gives $R\ge b^{i-1}(G\rho)^\delta=b^i\rho^\delta$. Hence every cell has density less than $G\rho$. There are at least $M/(2G)\ge C$ rows with average cell density at least $\rho/2$, since the others contribute at most half of $X$. Call these rows eligible.

**Placement claim.** For each eligible row and each partition of §3 with at most $C$ marks in $V$, some part contains at least $\rho K^{-a}|T_{i-1}|$ labels of $X$ in a single cell of that row.

Here is how this finishes (6). For each of $C$ eligible rows take all inclusion-minimal clades of $V$ meeting the placement threshold in some cell of the row. These exist by the claim (apply it with any one marked leaf) and are disjoint within a row. If the threshold is at most one, every represented leaf of the row is a candidate. At least $W_i/(4G)>C$ positions are represented, since the average is at least $\rho/2$ and the cap is $G\rho$. If the threshold exceeds one and there are fewer than $C$ candidates, mark one leaf in each. The marked singletons fail the threshold and every clade meeting it contains a candidate, hence a mark. This contradicts the claim. Thus §1.2 gives a disjoint choice across the $C$ rows.

In each chosen clade keep the labels in one witnessing cell. Their density in $T_{i-1}$ is at least $\rho K^{-a}\ge K^{-a(d-i+1)}$. By induction they support rooted agreements of size at least
```math
b^{i-1}\rho^\delta b^{-a/\eta}.
```
The two trees on the $C$ row indices, obtained by taking one representative per choice, have a rooted agreement by (2) of size at least
```math
1+\frac{\log C}{\log(4H)}\ \ge\ b^{1+a/\eta}.
```
Indeed the left side is $\Omega_\eta(t/\log t)$, while $`(1-2\eta)(1+\eta^3)<1`$. Disjoint clades on the opponent side and separate rows on the host side allow grafting the inner rooted agreements. This gives $R\ge b^i\rho^\delta$, contradicting (7).

## 5. Proof of the placement claim

Suppose it fails, and fix the eligible row and the offending partition. A part will always mean one of these same clades or singletons of $V$, even deep in the construction. For a subset $Y$ of a copy of $T_j$ denote its density there by $\sigma$ and the rooted score on its intersection with part $P$ by $R(Y\cap P)$, using the corresponding host and opponent restrictions. Define
```math
L_j(\sigma)=b^{j-1}\sigma^\delta b^{-3/\eta}
\qquad (0\le j\le i).
```

Starting with $Y=X$ at $j=i$, descend one level at a time. Write $n=i-j$ for the number of descents. Each step will either give a contradiction or pass to a subset of one cell with density at least $\sigma/8$. Some steps instead guarantee an increase to at least $G\sigma$. At all stages
```math
\sigma\ge\rho\,8^{-n}.\qquad\text{(8)}
```
At positive depth $n$ we also maintain
```math
R(Y\cap P)<L_j(\sigma)\quad\text{for every part }P.\qquad\text{(9)}
```
The first step uses the failure of the claim in place of (9). Reaching $j=0$ at positive depth is impossible, since its one leaf lies in a part and $`L_0(1)<1`$.

We describe the steps for $n\le 2\eta d$, $j\ge1$, then show why this suffices.

### 5.1 Concentration and a bound in each part

If $n>0$ and a cell has density $\sigma'\ge G\sigma$ in $Y$, keep all its retained labels. Condition (9) persists by restriction because $L_{j-1}(\sigma')\ge L_j(\sigma)$. This is an increase step.

Otherwise every cell has density less than $G\sigma$, also true at $n=0$. At $n=0$ use the fixed eligible row. At $n>0$ choose any row with average cell density at least $\sigma/2$, possible by averaging. At least
```math
W_j/(4G)\qquad\text{(10)}
```
positions in that row have density at least $\sigma/4$, by the cap and the row average.

Set $`\lambda_n=\min\{3,a(n+1)/2\}`$. In each position of this row the labels in any one part have density in the cell strictly below
```math
\sigma K^{-\lambda_n}.\qquad\text{(11)}
```
At zero depth this follows from the assumed failure, since $\lambda_0\le a$. At positive depth, a violation would give a subset of $T_{j-1}$ of density at least
```math
\sigma K^{-\lambda_n}\ge K^{-a(d-i)}8^{-n}K^{-\lambda_n}
\ge K^{-a(d-j+1)} .
```
Indeed $3n/t+\lambda_n\le a(n+1)$ for large $t$. Induction in (6) would give rooted score at least $b^{j-1}\sigma^\delta b^{-\lambda_n/\eta}\ge L_j(\sigma)$ within this part, contradicting (9). This is why the exponent in (11) starts small.

### 5.2 The incidences to remove

We will choose a position counted in (10) where all incidences of a specified kind together use at most $\sigma/8$ of the cell. There are two cases.

**Wide level with $`n\ge n_0=\lceil6/a\rceil`$.** Here $`\lambda_n=3`$. Use every nonempty intersection with a part as an incidence, i.e. threshold $`z=1`$. By (7) and $`R\le A`$ we may take $`p=q=K`$ in §3. For large $`t`$,
```math
Cp q< K^4/(4G),\qquad Cp K^{-3}<1/8.
```
Thus one position counted in (10) meets at most $Cp$ parts. By (11) these account for at most $\sigma/8$ of the cell, impossible since the position has density at least $\sigma/4$. Consequently at any such wide level only an increase step could have avoided contradiction.

**All remaining levels.** Use the threshold
```math
z=L_{j-1}(\sigma/8)
= b^{j-2}(\sigma/8)^\delta b^{-3/\eta}.
```
Take $p=b^i\rho^\delta/z,\ q=K/z$. The chain bounds hold by §3 and (7). The following estimates are uniform for $0\le n\le 2\eta d$:
```math
p\le b^{n+2+3/\eta}8^{(n+1)\delta}
\le\min\{K^{3\eta},K^{a(n+1)/8}\},
\qquad q\le K^{1+\eta}/b^j .\qquad\text{(12)}
```
Indeed the first inequality uses (8). For the second, the base-$`K`$ logarithm of the middle expression is
```math
(n+2+3/\eta)\frac{\log b}{t}+\frac{3(n+1)\delta}{t}
\le 2\eta+o(1),
```
and divided by $n+1$ it is $o(1)$, for fixed $\eta$. For $q$, the extra factor over $K/b^j$ is at most
```math
b^{2+3/\eta}\left(8^{n+1} K^{a(d-i)}\right)^\delta ,
```
whose base-$`K`$ logarithm is at most $a/\eta+o(1)=\eta^3+o(1)$, using $d\log b/t\to1$.

It follows that
```math
Cpq<W_j/(4G),\qquad CpK^{-\lambda_n}<1/8.\qquad\text{(13)}
```
For the first, $4GCpq\le 8K^{1+5\eta+a/8}/b^j$. For the second, when $`\lambda_n<3`$ the exponent after allowing a factor two is at most $a/8+a(n+1)/8-a(n+1)/2\le-a/4$. When $\lambda_n=3$ use $`a/8+3\eta-3<0`$.

By (4) and (10) some position of density at least $\sigma/4$ is incident to at most $Cp$ parts at threshold $z$. **Remove just the labels in those parts in that position**, using (11) and (13) to lose at most $\sigma/8$ of the cell. Pass to the remaining set in the position. Its density $\sigma'$ is at least $\sigma/8$. In each remaining part the rooted score is below $z\le L_{j-1}(\sigma')$. This proves (9) at the next stage, including when this is the first descent. If $z\le1$, no nonempty part could remain, itself a contradiction.

### 5.3 Termination

If level zero is reached, (9) is impossible. Otherwise, after the first $n_0$ descents, any $s+w$ successive positive levels in decreasing order contain a full run of $w$ wide levels. This follows from the period $s$ and the consecutive width $w$. All steps in that run must be increases by §5.2. For large $t$,
```math
n_0+s+w\le 2\eta d,
```
since $n_0$ is fixed and $(s+w)/d\to\eta+3\eta^3$. If the run is completed the new density is at least
```math
\rho\,8^{-d}G^w\ge K^{-ad}8^{-d}K^{3ad}>1,
```
impossible. Hence the descent cannot continue or end without a contradiction. This proves the placement claim and completes the induction.

## 6. Size and conclusion

Take all labels of $T_d$ and root an arbitrary unrooted opponent at an edge. If $`A<K`$, (6) gives $R\ge b^d\ge K$, a contradiction. Thus suppressing the host root supplies the required unrooted host.

There are at most $(d/s+1)w$ wide levels, a fraction at most $3\eta^2+3\eta^3+o(1)$. Each adds at most $4t$ bits over the ordinary width. For every $j\le d$ the ordinary unrounded width exceeds one since $`b^d<Kb`$. Hence
```math
\begin{aligned}
\log n(K)&\le dH+\sum_{j=1}^d\log W_j\\
&\le dH+d((1+10\eta)t+1)-\frac{d(d+1)}2\log b+4t(d/s+1)w .
\end{aligned}
```
Using $d\sim t/((1-2\eta)\log t)$, the upper limit after division by $t^2/\log t$ is at most
```math
\frac{1/2+12\eta+12\eta^2+12\eta^3}{1-2\eta}.
```
Let $\eta$ tend to zero after taking this upper limit. With (3) this proves the theorem.


## Appendix A. A simpler host with a weaker constant

This appendix is independent of the rest. It adjusts the parameters of the host in §4 of the earlier proof, using the same sizes throughout, and gives $`\limsup q(k)\le 6+4\sqrt2`$, where $`q(k)=\ln n(k)\ln\ln k/(\ln k)^2`$. The adjustment was suggested by an AI referee (Anthropic Claude) of the earlier proof. Use base-two logs as before. Fix $`0<u<g`$ and $`0<e<g-u`$. With $K=2^t$ use
```math
H=\lceil gt\rceil,\quad M=2^H,\quad C=\lceil K^e\rceil,\quad
W=\lceil 16 C K^{2+u}\rceil .
```
Build trees just as in §4 with these same parameters at every level. Write
```math
F=16CK^2,\qquad h_0=\log_K F/u,\qquad
b=\left(\frac{et}{\log(4H)}\right)^{1/(1+h_0)} .
```
For large $t$, $b>1$. For a nonempty subset of density $\rho$ at level $j$ and $`A<K`$, we claim $R\ge b^j \rho^{\log_K b/u}$. At $j=0$ this holds. A cell of density at least $K^u\rho$ gives the induction immediately as in §4. Otherwise there are at least $M/(2K^u)\ge C$ eligible rows with average cell density at least $\rho/2$.

Write $N$ for the size of a cell. In each eligible row use minimal opponent clades containing at least $D=\rho WN/F$ labels of this row. Since a nonempty cell has density at least $1/N$ and all densities are below $K^u\rho$, we have $D\ge K^u\rho N>1$. The root suffices, and each minimal clade contains less than $2D$ labels of the row by its two children. If fewer than $C$ such clades exist, take the paths to them. Outside the clades the leaves are partitioned by subtrees hanging off the union of these paths, each with fewer than $D$ row labels (otherwise there would be another minimal clade). Assign each such subtree to a path from which it hangs.

For one path join those subtrees to positions where they meet this row. A matching of more than $(K-1)^2$ edges gives an increasing or decreasing chain of length $K$ by the distinct pairs of chain lengths ending at matched edges. Indeed in increasing position order each later edge extends an increasing or decreasing chain from each earlier one. Either chain contradicts $`A<K`$ by the comb argument in §3. The endpoints of a maximal matching cover all edges. Each subtree endpoint costs at most $D$ labels and each position endpoint at most $K^u\rho N$. Thus the row count is at most
```math
2CD+CK^2(D+K^u\rho N)
\le\rho WN\left(\frac{1}{8K^2}+\frac1{16}+\frac1{16}\right)<\rho WN/2,
```
impossible. Each of $C$ eligible rows therefore offers at least $C$ clades. Select disjoint ones by §1.2. In each, some position supplies at least $D/W=\rho N/F$ labels. As before the row indices give a rooted agreement of size at least $\log C/\log(4H)\ge b^{1+h_0}$ by (2). Each selected inner agreement has size at least
$b^{j-1}(\rho/F)^{\log_K b/u}=b^{j-1-h_0}\rho^{\log_K b/u}$ by induction. Joining proves the claim.

Taking $\lceil t/\log b\rceil$ levels and full density forces $K$ leaves. Since $\log b\sim \log t/(1+(2+e)/u)$ and $\log(MW)=(g+2+u+e)t+O(1)$, the resulting upper constant is
```math
(g+2+u+e)(1+(2+e)/u).
```
Let $e\downarrow0$, then $u\uparrow g$. The result is $6+2g+4/g$, minimized at $g=\sqrt2$ with value $6+4\sqrt2$. This proves the bound.


## Appendix B. A convergence estimate

One can also obtain
```math
\frac12-O\!\left(\frac1{\ln\ln k}\right)
\ \le\ \frac{\ln n(k)\,\ln\ln k}{(\ln k)^2}
\ \le\ \frac12+O\!\left(\frac{\ln\ln\ln k}{\ln\ln k}\right).
```
We give the uniformity checks separately because §§4–6 took $\eta$ fixed.

Write $h=\log t$. In §2, $\log F=h+O(1/t)$ and $D=t/h+O(1)$. The expression for $\log N_D$ in (3) is $t^2/(2h)+O(t)$, since $D\log(2D)=O(t)$.

For the other direction set $\eta=3\log h/h$ for large $t$, still taking $a=\eta^4$. Now $t^{1-2\eta}=t/h^6$, $\log b=h(1+O(\eta))$, $d=(t/h)(1+O(\eta))$, $\delta=o(a)$ and $1/t=o(a)$. We check the size requirements in order.

* In §4 we still have $M/(2G)\ge C$ and $W_i/(4G)>C$ since $W_i\ge K^{10\eta}/b$ and $\eta t\gg h$. For the rooted row agreement, $\log C/\log(4H)\ge at/(16h)$, whereas $b^{1+a/\eta}\le (t/h^6)t^{\eta^3}=(1+o(1))t/h^6$, since $\eta^3 h\to0$. The former dominates because $ah^5\to\infty$.
* In (11) it suffices that $3/t\le a/2$. For (12), the expression bounding $\log_K p$ is at most $2\eta(1+O(h/t))+O(\delta)+O(d\delta/t)=2\eta+o(\eta)$. Divided by $n+1$ the original expression is $O(\delta)=o(a)$. The extra logarithm in the bound for $q$ is at most $\eta^3(1+O(h/t))+O(\delta+d\delta/t)=o(\eta)$. All constant factors in (13) are absorbed since $at\to\infty$. The wide-level inequalities have slack bounded away from zero in base-$`K`$ logarithms.
* We have $n_0=O(1/a)=o(\eta d)$, $s\sim\eta d$, $w\sim 3\eta^3 d$. Thus the descent still terminates within $2\eta d$ steps or at level zero, and $K^{2ad}8^{-d}>1$. The wide fraction is $O(\eta^2)$. The size inequality of §6 now gives $\log n(K)\le(1/2+O(\eta))t^2/h$.

Passing from $K=2^t$ to arbitrary $k$ changes the scale by a relative $O(1/t)$ between consecutive powers. Passing to the natural-log normalization costs a relative $O(1/h)$ since $\ln\ln K=\ln t+\ln\ln 2$. This proves the estimate.

In particular, if $g(N)$ is the best guaranteed agreement size among hosts of order $N$, then
```math
\ln g(N)\sim\sqrt{\ln N\,\ln\ln N}.
```
Adding leaves to a host preserves its guarantee by restriction of the opponent, so $g(N)\ge k$ exactly when $N\ge n(k)$. For $y=\ln N$ and a fixed $c>0$, put $k=\lfloor\exp(c\sqrt{y\ln y})\rfloor$. The theorem gives $\ln n(k)\sim c^2 y$ since $\ln\ln k\sim(\ln y)/2$. Taking $c$ arbitrarily close to one from both sides proves the inversion.

