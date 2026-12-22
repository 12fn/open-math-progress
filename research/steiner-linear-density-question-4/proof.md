# The linear Steiner sequencing constant

A Steiner triple system is a collection of three-element blocks covering each unordered pair of distinct points exactly once. We answer [Blackburn and Etzion, Question 4](https://arxiv.org/pdf/2001.09103#page=36) by an absolutely convergent series of explicit rationals with a geometric error bound. The key is to realize the finite approximations at **all** large admissible orders.

Write $L(v)$ for the greatest $\ell$ attained by a Steiner triple system on $0,\ldots,v-1$ in which $\max B-\min B\ge\ell$ for every block $B$. All limits in $v$ run over $v\equiv1,3\bmod 6$.

## 1. An exact series

Use labels $0,\ldots,m-1$. Put $d=m(m+1)/2$. Rows are unordered pairs of labels, with repetition. Set $b_{ii}=1$ and $b_{ij}=2$ for $i<j$. For $0\le k<m$ make the $d$-row matrix $A(m,k)$ by the following rule.

* For each $i\le j\le l$ with $l-i\ge k$, add a column with one unit in each of rows $ij,il,jl$, adding multiplicities.

Put $F(m,k)=1$ if $A(m,k)x=b$ has a nonnegative solution, and $0$ otherwise. Set $F(m,k)=0$ for $k\ge m$. These bits have a formula using integers only. For each choice of $1\le s\le d$ columns $C$ (regarded as a matrix), form
$$
D=\det(C^TC),\qquad z=\mathrm{adj}(C^TC)C^Tb .
$$
The bit is 1 exactly when at least one choice has $D>0$, $z\ge0$ and $Cz=Db$. Indeed a solution with minimal support has independent columns, since one can move along any dependence to delete at least one positive entry. The converse uses $z/D$. For efficient evaluation one can instead use rational linear programming.

**Theorem.** Start with $q_0=0$. For $r\ge1$ use just two bits,
$$
 e_r=F(2^r,2q_{r-1})+F(2^r,2q_{r-1}+1)-1,\qquad
 q_r=2q_{r-1}+e_r.
$$
Then
$$
 \boxed{\displaystyle\lim_{v\to\infty}\frac{L(v)}v
   =\alpha=\sum_{r=1}^{\infty}2^{-r} e_r},\qquad
 \left|\alpha-\frac{q_r}{2^r}\right|\le 2^{-r}.
$$
In particular this determines the value to arbitrary precision with a specified truncation error. The coefficients involve no Steiner systems or limits. Section 6 gives numerical bounds by two smaller tests.

### The upper bound and the digits

Let $a_m$ be the largest feasible $k$. A useful equivalent test is the existence of three random labels with each pair independent uniform and span at least $k$ almost surely. From $x$, draw a column with probability $3x_T/m^2$ and randomly permute its entries. This is a probability distribution by summing the rows. An unordered pair of slots has law $b/m^2$, so an ordered pair is uniform. Conversely take the law of the sorted triple times $m^2/3$. This also proves feasibility at 0.

For fixed $m$, partition a good order into $m$ consecutive bins by cutting at $\lfloor iv/m\rfloor$. We claim
$$
 \limsup_v L(v)/v\le (a_m+1)/m.
$$
Indeed a triple of span at most $a_m$ fits inside at most $a_m+1$ bins. If this bound failed, a uniform block in random order along a subsequence would have label span at least $a_m+1$, with each ordered pair of points uniform distinct by pair coverage. A subsequential limit of these finite probability vectors gives independent uniform label pairs, a contradiction.

Refining each label independently to one of two equal sublabels gives $a_{2m}\ge2a_m-1$. Merging consecutive pairs gives $a_m\ge\lfloor a_{2m}/2\rfloor$. Hence $a_{2m}-2a_m\in\{-1,0,1\}$, and by monotonicity in $k$ we have $q_r=a_{2^r}$. The partial sums are $q_r/2^r$ with absolute tail at most $2^{-r}$.

The main step will be to prove
$$
 \liminf_v L(v)/v\ge (a_m-1)/m.\qquad\text{(1)}
$$
Together with the upper bound this proves the series formula. For a two-sided enclosure use $(q_r-1)/2^r$ as the lower endpoint and $(q_r+1)/2^r$ as the upper endpoint.


## 2. From a positive profile to integral counts

Fix $m$ and $k\ge1$ with $2k\le m-1$. Suppose $A=A(m,k)$ has a solution $x$ strictly positive on every column. We prove that at **every sufficiently large admissible order** the pairs of the binned point set can be partitioned into triples of these types. Here and below the equation for $x$ is $Ax=b$.

Use the graph on labels joining $a,b$ if $|a-b|\ge k$. It is connected, since each vertex sees at least one of $0,m-1$, which see each other. It contains the triangle $0,k,m-1$. Call its edges far pairs. Any triple containing a far pair is allowed.

### Global counts

Take the quotient of the free abelian group on unordered label pairs by the integer span of the columns. Write $E_{ij}=E_{ji}$ for the class of a basis vector. For every far pair $a,b$,
$$
 E_{ai}+E_{bi}=-E_{ab} \quad\text{for all } i .
$$
Thus for fixed $i$, the values $E_{ai}-E_{a0}$ at adjacent $a$ are negatives of one another. An odd cycle and connectedness make them a common element $h_i$ with $2h_i=0$. Symmetry now gives $E_{ij}=g+h_i+h_j$, where $g=E_{00}$. Any column gives $3g=0$.

Let $n_i=v/m+O(1)$ be the actual bin sizes. The vector $B$ of pair counts, $\binom{n_i}2$ and $n_i n_j$, has class
$$
 \binom v2 g + \sum_i n_i(v-1)h_i=0.
$$
The equality uses exactly the usual congruences $3\mid\binom v2$ and $2\mid v-1$. Therefore $B$ belongs to the column lattice. In particular $A$ has full row rank since its quotient is torsion.

We use the following elementary rounding fact. For a fixed integer matrix $M$ and $b'\in M\mathbb Z^s$, a real vector $y$ with $\|My-b'\|_\infty=O(R)$, $R\ge1$, can be replaced by an integer solution to $My'=b'$ within $O(R)$ in each coordinate. First use a fixed linear right inverse on the image to correct the error over the reals. Round down coordinatewise. The remaining error belongs to the lattice and ranges over a fixed finite set, so correct by one fixed integer preimage per possible error.

Apply this fact to $y=v^2x/(2m^2)$, since $B=v^2 b/(2m^2)+O(v)$. We obtain integer triangle counts
$$
 A t=B,\qquad t_T=v^2 x_T/(2m^2)+O(v).
$$
All counts are positive for large $v$.

### Local counts

Write $r_i(T)$ for the multiplicity of $i$ in type $T$. For a fixed label $i$, make a matrix $M_i$ with columns indexed by $T$ containing $i$. The column lists the multiplicities of the two remaining labels after deleting one $i$. Its lattice is all vectors of even coordinate sum. Indeed the columns include the unsigned edge vectors of all far pairs. Modulo these vectors the unit vectors at adjacent labels are negatives, so again all agree and twice any one vanishes. Every column has sum two.

For each point $u$ in bin $i$ we require integer counts $t_{u,T}$ of incident triangles of each type containing $i$, with
$$
 M_i t_u=(n_j-\mathbf1_{j=i})_j,\qquad
 \sum_{u\text{ in }i} t_{u,T}= r_i(T)t_T .\qquad\text{(2)}
$$
The common average $y_T=r_i(T)t_T/n_i$ solves the first equation. Indeed $At=B$ counts the cross pairs once and an internal pair has two ends in bin $i$. Since $v-1$ is even the rounding fact gives one solution $z$ within $O(1)$ of $y$. To arrange the totals, expand $n_i(y-z)$ in a fixed integer basis of $\ker M_i\cap\mathbb Z^s$, where $s$ is the number of its columns. Such a basis exists by the subgroup theorem for free abelian groups and is real-linearly independent by rational elimination. Its coefficients are integers of size $O(n_i)$. Split each coefficient as evenly as possible among the $n_i$ points and add the corresponding combinations of basis vectors to $z$. This proves (2) with $t_{u,T}=y_T+O(1)$, positive for large $v$.

For each pair of bins $i,j$, including $i=j$, color the edges of its complete bipartite graph or clique by types containing the pair. Write $A_{ij,T}$ for the pair multiplicity in $T$. The prescribed degree in color $T$ at a point $u$ of bin $i$ toward bin $j$ is
$$
 (r_j(T)-\mathbf1_{i=j}) t_{u,T}.
$$
The total number of edges in that color must be $A_{ij,T}t_T$. The degree prescriptions give exactly this sum on either side for different bins and twice this sum for equal bins, by (2). They sum to the available degrees. With
$$
 p_{ij,T}=A_{ij,T}t_T/B_{ij}
$$
each prescribed degree equals $p_{ij,T}$ times the available degree up to $O(1)$, and these proportions converge to positive constants for all the colors used.


## 3. Realizing the counts

We give the details of the edge coloring and the design input. The number of bins and all pattern sizes in this section are fixed as $v$ grows.

### Typical graphs with exact degrees

Color all edges independently with the indicated probabilities in each bin pair. With probability tending to one, the following hold simultaneously.

1. Each color degree differs from its target by $O(v^{2/3})$. Each color edge count in a bin pair differs by at most $v^{4/3}$.
2. For any fixed bounded list of distinct points, a specified bin of common neighbors and a prescribed available color for each incident edge to the list, the number of such neighbors is the bin size times the product of the corresponding probabilities, plus $O(v^{2/3})$. Exclude the listed points themselves.

These follow from the usual Hoeffding bound for sums of independent indicators. In the second assertion different candidate neighbors use disjoint edge sets, and excluding the list costs $O(1)$. For any fixed bound on the length of the list there are polynomially many tests, while each failure probability is at most $2\exp(-\Omega(v^{1/3}))$. Take the length bound at least $3h$, where $h$ is the fixed constant below.

First fix total edge counts within each bin pair by recoloring edges from a surplus color to a deficit color. This takes $O(v^{4/3})$ changes per pair. Always avoid points already used at least $v^{2/3}$ times in this operation. They number $O(v^{2/3})$, so only $o(v^2)$ edges are excluded whereas each surplus color has $\Omega(v^2)$ edges.

Now fix the degrees within a bin pair, working on one side at a time for a bipartite graph and on all points together for a clique. At each point write down a token of color $a$ per unit of surplus degree of that color. Assign these token positions the desired deficit colors. The two lists have identical color totals by the exact edge counts, so a permutation of token colors suffices. It can be performed by transpositions using each position at most twice. Indeed on a cycle numbered modulo its length the shift by one is the composition of $i\mapsto-i$ and $i\mapsto1-i$.

When swapping colors $a,b$ between positions at different points $u,w$, find a common neighbor $z$ with $uz$ of color $a$ and $wz$ of color $b$, then exchange the two edge colors. For a same-point swap or identical colors only the token list needs updating. Swaps preserve all color degrees at the helper $z$, including on the other side in the bipartite case. The changes in token counts therefore track the changes in degrees exactly. Only $O(v^{2/3})$ swaps use any given point as a token owner and $O(v^{5/3})$ swaps are needed in total. Avoid helpers already used $v^{5/6}$ times, excluding $O(v^{5/6})$ points. Throughout the procedure every point has seen $O(v^{5/6})$ incident changes. Thus the initial $\Omega(v)$ choices of helper from assertion 2 lose only $o(v)$ possibilities. This proves inductively that all swaps can be made.

After all corrections, assertion 2 holds with error $o(v)$ uniformly, since only changes incident to listed points can affect a test. In particular it holds with the actual edge densities, which equal the given probabilities.

### Applying the decomposition theorem

We use [P. Keevash, *The existence of designs II*, Theorem 7.8](https://arxiv.org/pdf/1802.05900#page=56), with Definitions 7.5 and 7.7. We spell out the specialization to avoid assuming any rounding theorem for arbitrary fractional Steiner systems.

For each $T$, form the graph $G$ of edges colored $T$ on the union of its involved bins. Take $H=K_3$ with its vertices partitioned by the labels of $T$, and take the corresponding bins as host parts. Thus the partition has sizes either $(1,1,1)$ or $(2,1)$. An edge index is the unordered pair of its part labels. Only indices of $H$ occur in $G$. A partite copy must use exactly the prescribed multiplicities of vertices.

* **Divisibility.** For a set of zero, one or two host vertices the vector of counts of edges of each index containing that set must belong to the integer span of the corresponding vectors for sets in $H$ with the same part multiplicities. For the empty set it is $t_T$ times the edge-count vector of $H$. At $u$ of label $i$ it is $t_{u,T}$ times the degree vector of a vertex of $H$ of that label. At a pair it is zero or the appropriate unit vector. This includes the even cross degree required at the singleton part of a $(2,1)$ triangle.
* **Sizes and densities.** Write $n$ for the order of this graph. Each part has size asymptotic to $n/2$ or $n/3$, in particular at least $n/h$ for the theorem's $h=2^{50\cdot 3^3}$. All required edge densities exceed some fixed $d>0$, which we take smaller than 1. The multiplicities are at most 1. Thus for large enough $n$ the theorem's lower bound on $d$ (a constant times a negative power of $n$) and its multiplicity bound hold.
* **Typicality.** For a fixed partial embedding respecting parts, prescribe further edges with at least one new endpoint, of indices from $H$. The count of injective extensions is $(1+o(1))$ times the unrestricted part-respecting extension count times the product of the densities of the prescribed edges. Indeed expose the new points one by one. Each step prescribes the adjacencies to earlier points and excludes at most a bounded number of used vertices. Assertion 2 after correction gives the required factor with relative error $o(1)$ uniformly. This works for every test of Definition 7.7, since a rank-$h$ extension lies in $[3]\,(h)$ and has at most $3h$ vertices by Definitions 2.8–2.9. In particular we can take the relative error smaller than the fixed positive tolerance of Theorem 7.8 for our $d$.

The theorem now gives a partite triangle decomposition of each color graph. These graphs partition all pairs, so the union is a Steiner triple system of allowed types. This completes the positive-profile construction.

## 4. Removing positivity and proving (1)

Suppose $F(m,k)=1$ with $k\ge2$. Refine each label independently and uniformly into $s$ sublabels. We have pairwise independent uniform coordinates on $M=ms$ labels with span at least $s(k-1)+1$. Smooth each independently by a random step $-1,0,1$ of equal probabilities, holding in place if the step would exit the interval. This doubly stochastic transition preserves uniformity and the pair independences. The span is now at least $K=s(k-1)-1$, positive for large $s$. In the original law a pair of equal central labels has positive probability and needs a third label at distance at least $k$, so $k\le\lfloor m/2\rfloor$. Hence $2K<M$.

We claim the positive columns of the resulting solution span $\mathbb R^{M(M+1)/2}$. Let the symmetric array $w$ annihilate those columns. For any labels $i,j$ the unsmoothed refined triple has some occurrence $(i,j,l)$ of positive probability. Consequently
$$
 w_{ab}+w_{al}+w_{bl}=0
$$
for all $a,b$ within one step of $i,j$ respectively, by independent smoothing and holding the last coordinate still. For $i,j<M-1$ the four choices $a=i,i+1$ and $b=j,j+1$ show that every adjacent mixed difference of $w$ vanishes. Summing differences gives $w_{ij}=w_{i0}+w_{0j}-w_{00}=u_i+u_j$. In the same equations vary just $a$ by one step to obtain $2(u_{i+1}-u_i)=0$. Thus $w$ is constant and the equations force zero.

We can therefore give every missing allowed column a small positive amount. Express the added vector as a linear combination of the already positive columns and subtract those coefficients there. Scaling the additions sufficiently small preserves positivity on this finite set. Sections 2–3 now apply at $M,K$. The distance across at least $K$ bin steps is at least $(K-1)v/M-O(1)$ by the intervening bins. Hence
$$
 \liminf_v L(v)/v\ge (K-1)/M=(k-1)/m-2/(ms).
$$
Let $s$ grow after taking the liminf. With $k=a_m$ this proves (1), which is trivial if $a_m\le1$. This finishes the theorem. More explicitly, for any $\varepsilon>0$ choose $m=2^r$ so that $2/m<\varepsilon/2$ and then $s$ so that $2/(ms)<\varepsilon/4$. When $a_m\ge2$, the fixed positive profile just constructed, with cuts at the rounded multiples of $v/M$, gives span at least $(\alpha-\varepsilon)v$ for all sufficiently large admissible $v$. We can require $a_m\ge2$ by increasing $r$, by the positive lower bound in Section 6 or by the supplied cyclic construction. All finite choices can be made by search. In particular, after fixing a coloring with the required degrees, one may search each color graph for its partite decomposition and retry colorings if necessary. Existence is guaranteed for fixed accuracy. No practical running time for finding the resulting systems is asserted.

Equivalently, $\alpha$ is the maximum possible almost sure lower bound on the range of three pairwise independent uniforms on $[0,1]$. Indeed, binning any such variables gives the upper bound $(a_m+1)/m$, and independently filling bins of a feasible solution uniformly gives a range at least $(a_m-1)/m$. Attainment follows by weak compactness on the cube, continuity of the pair projections and closedness of each range lower bound. In particular any such continuous law is a certificate for the all-orders asymptotic lower bound.


## 5. An effective finite-order upper bound (withdrawn as stated)

> **Correction (21 December 2026).** Inequality (3) below is not proved. The last step says each point moves at most $\max_i p_i$. That is false: a point can move about 1.5 bin widths, for example 30 positions with bin width 20 at $v=259$. The constant 2 would have to be about 3, and we do not claim that version either. The rest of the section is kept for the record. Nothing else in this proof uses (3).

One can also transfer *directly* from a single finite system to the continuous problem, paying a square-root error for the missing diagonal. For $v\ge256$ admissible an earlier version claimed
$$
 \boxed{L(v)\le\alpha v+2\left\lceil\frac{v}{\lfloor\sqrt v\rfloor-3}\right\rceil.}\qquad\text{(3)}
$$

Set $m=\lfloor\sqrt v\rfloor-3$, $n=\lfloor v/m\rfloor$. Partition the points in order into $m$ bins with sizes $n_i\in\{n,n+1\}$, indexed from zero, and put $p_i=n_i/v$. Use the corresponding partition into intervals of these lengths on $[0,1]$, with midpoints $s_i$. In particular position $x$ lies in its bin when represented by $x/v$. We have
$$
 \sqrt v+2\le n\le\sqrt v+6,\qquad n(n+1)\le2v .
$$
Indeed $v/(\sqrt v-3)\ge\sqrt v+3$ and $v/(\sqrt v-4)\le\sqrt v+6$ for $\sqrt v\ge16$, which also gives the last estimate.

Take a uniform random block of an optimal system in random order. Each pair of its bin labels has distribution
$$
 P_{ij}=\frac{n_i(n_j-\mathbf1_{i=j})}{v(v-1)}.
$$
For a label $i$ we will output label $i$ or $i+1$ by a fair sign (plus keeps $i$). The $m+1$ output intervals have cuts at the midpoints $s_i$, so fair individual signs give exactly the desired lengths as marginal probabilities. The signs will be correlated, conditional on the original triple. Define
$$
 H_i(a)=\mathbf1_{a<i}+\tfrac12\mathbf1_{a=i},
 \quad C_{ij}=4s_{\min(i,j)}(1-s_{\max(i,j)}).
$$
Under the single-label distribution $p$, $H_i$ has mean $s_i$ and
$4\mathrm{Cov}(H_i,H_j)=C_{ij}-\mathbf1_{i=j}p_i$.
This follows from $H_i H_j=H_i$ when $i<j$ and $H_i^2=H_i-\tfrac14\mathbf1_{a=i}$.

Choose conditional sign correlations at a pair of labels $i,j$ to be
$$
 \rho_{ij}=\frac{v(C_{ij}-\mathbf1_{i=j}p_i)}{n_i(n_j-\mathbf1_{i=j})}.
$$
To check compatibility, put $u=v/n^2$. Then
$$
 0\le\rho_{ij},\qquad u(C_{ij}-3/n)\le \rho_{ij}\le u C_{ij}.
$$
For $i\ne j$ use $n^2/(n+1)^2\ge 1-2/n$ and $0\le C_{ij}\le1$. For $i=j$, nonnegativity follows from the variance formula. If $n_i=n$, use $1/n\le p_i\le2/n$ and $C_{ii}\le1$ to bound $\frac{n}{n-1}(C_{ii}-p_i)$ on both sides. If $n_i=n+1$, the factor is $n/(n+1)$ and the loss is at most $1/(n+1)+p_i\le3/n$.

For $s_i=x\le s_j=y\le s_l=z$, the smallest of the three $C$ entries is $C_{il}$ and
$$
 C_{ij}+C_{jl}-C_{il}=4[y(1-y)-(y-x)(z-y)]\le1.
$$
Thus any two correlations minus the third sum to at most $u(1+3/n)\le1$, using $n\ge\sqrt v+2$. Given the three labels $(a_1,a_2,a_3)$, assign signs $\sigma\in\{-1,1\}^3$ probabilities
$$
 \tfrac18\left(1+\sum_{b<c}\rho_{a_b a_c}\sigma_b\sigma_c\right).
$$
These are nonnegative by the inequalities just proved. Summing over the signs gives mass one, fair marginals and the stated pair correlations.

For any two outputs, consider the event that their labels are at most $i,j$ respectively. The conditional mean of the first indicator is $H_i(a)$ for its initial label $a$, and its centered value is $\tfrac12\sigma\mathbf1_{a=i}$. With independent signs the event would have probability $s_i s_j-\mathrm{Cov}_p(H_i,H_j)/(v-1)$ by sampling two distinct points. The extra term from our signs is precisely $P_{ij}\rho_{ij}/4=\mathrm{Cov}_p(H_i,H_j)/(v-1)$. Hence the joint cumulative probabilities factor, proving pairwise independence.

Finally sample independent uniform locations in the three selected output intervals conditional on the outputs. These are now pairwise independent uniforms on $[0,1]$. Each has moved at most $\max_i p_i$ from its original position divided by $v$, since the new interval runs between neighboring midpoints or to an endpoint. The range is at least $L(v)/v-2\max_i p_i$. The characterization at the end of Section 4 gives (3).


## 6. Certified evaluation

The dyadic series in Section 1 has the following initial values.

| $r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| $q_r$ | 0 | 1 | 2 | 5 | 9 | 19 | 38 |
| $e_r$ | 0 | 1 | 0 | 1 | $-1$ | 1 | 0 |

[series.py](series.py) checks [digits.txt](digits.txt). For $m=2$, a nonconstant triple would have one equal pair, whereas three uniform independent pair marginals give expected count $3/2$. For each subsequent $m$, two arrays indexed by unordered pairs certify feasibility at $q_r$ and infeasibility at $q_r+1$.

* A feasible seed $w$ gives initial integer amounts $10^{11}+\max(0,w_{ij}+w_{il}+w_{jl})$ with target $10^{17}b$. Multiply everything by six and correct the residual. The formulas use the column differences from Section 2 along the far triangle and its incident edges, now as exact vector identities. The checker explicitly verifies the resulting coefficients are nonnegative and give **all** the target entries.
* From an infeasible seed $w$ take $B$ the maximum three-entry sum on the columns under test. The checker verifies $B-3w$ has nonnegative sum on every column and negative dot product with $b$.
* Beyond the stored prefix the script includes a reference decision procedure by rational Phase I simplex with Bland's pivot rule. The dense reference procedure is for small tests and is expensive as $m$ grows.

### A more accurate calculation using relative order inside bins

Use $m$ bins of positive integer widths $p_i$ with $p_i=p_{i+k}$ whenever both occur, scaled to total length 1. Put
$$
 P=\sum_{i<m}p_i,\qquad c=\sum_{i<k}p_i/P .
$$
Write a point as its bin label and its offset in that bin as a fraction of the width. Translation by $c$ advances $k$ bins with unchanged offset whenever possible. Thus if a point in bin $i$ has strictly smaller offset than one in bin $j$, their distance is at least $c$ exactly when
$$
 j-i\ge k\quad\text{or}\quad i-j>k.
$$
Indeed, at exactly $k$ bins of separation compare offsets, and at fewer or more bins even the extreme positions give the asserted test, up to endpoints of measure zero. A word $(i,j,l)$ in **increasing offset order** is legal when at least one of its three ordered pairs passes this test.

For an **upper** certificate take a matrix $w$ such that
$$
 w_{ij}+w_{il}+w_{jl}\ge0\quad\text{on legal words},
 \qquad \sum_{i,j}p_i p_j w_{ij}<0.
$$
In a law of pairwise independent uniform points, offsets are pairwise independent uniform with no ties almost surely. For each pair the labels are independent of its two offsets. Ordering that pair by offset therefore gives expected weight $P^{-2}\sum p_i p_j w_{ij}<0$. Summing over the three pairs contradicts support on ranges at least $c$. Since the continuous maximum is attained, $\alpha<c$.

For a **lower** certificate give legal words nonnegative integer masses, with each of the three ordered pair projections equal to $(S p_i p_j)_{ij}$ for some positive $S$. Sample a word proportionally to mass and independently take the three order statistics of three independent uniform offsets. Match in order and randomly permute the three resulting points. For any two slots after permutation, conditional on their two distinct ranks the labels are independent with probabilities $p_i/P$ regardless of ranks, and independent of the order statistics. Averaging over the ranks makes the two offsets independent uniforms and preserves independence from the labels. Thus the two actual points are independent uniforms. Legality gives range at least $c$, so Section 4 gives $\alpha\ge c$.

### Exact certificate format

[check.py](check.py) uses integer arithmetic and fractions. The first line of each table gives $m,k,a,b,S,F$. Set $p_i=a$ when $i\bmod k<m\bmod k$ and $p_i=b$ otherwise.

* [upper.txt](upper.txt) gives $w$ directly in row order. The final two header entries are unused.
* [lower.txt](lower.txt) gives three matrices $U,V,W$ in row order. For each legal word start with
$$
 b^2\bigl(F+\max(0,U_{ij}+V_{il}+W_{jl})\bigr).
$$
The checker computes the three residual matrices (target minus actual), then produces a sparse signed correction. To see the formula, first place each residual entry on the word having that pair in the indicated slots and zero in the remaining slot. Subtract the three one-coordinate residual marginals on the axes and add the common total at $(0,0,0)$. The marginals agree on common slots because the targets and the initial arrays are themselves consistent. Projecting onto any pair now gives its residual by cancellation.

For a forbidden word $(i,j,l)$ change $i$ to an endpoint $u$ more than $k$ from $j$. Let $v'$ be an endpoint more than $k$ from $l$. Use the odd walk from $j$ to $l$ via $u,v'$ if distinct, and via $u,k+1,m-1-u,u$ if equal. The checker requires $m\ge2k+3$, so every step has length greater than $k$. For each step take its even-position label $s$ and odd-position label $t$ (starting at position zero). Add the difference of words $(i,s,t)-(u,s,t)$ with alternating signs starting positive, in addition to $(u,j,l)$. All are legal. The last two slots' pair cancels in each difference. The other two pair projections telescope along the walk, giving exactly the original word's projections after the replacement.

For safety, the checker independently tests legality and nonnegativity at every corrected location and verifies every final projection entry, using all legal words for the starting array. No tolerance or numerical solver result enters either test.


As a second verification, [audit.py](audit.py) enumerates the words by the actual locations at offsets $1/4,1/2,3/4$. These offsets give the same legality as any strictly increasing offsets. For the lower test, if $R$ is the sum of absolute residuals over the three projections, the correction before legal replacement has sum of absolute values at most $7R$. Each of its seven terms comes from entries of a residual matrix by summation. Each replacement uses at most eleven words with signs. Thus $77R<Fb^2$ suffices without computing the corrected entries. This verifier also evaluates the upper sum and checks the legal-word inequalities.

**Strictness of the lower bound.** The positive reserve on every legal word after correction even gives $\alpha>c$ here. The correction formula works for real residuals of any consistent pair targets, and its size bound is independent of the widths. Perturb the widths continuously while keeping the same period. The list of legal words stays fixed, and a sufficiently small change of the targets can be corrected within the positive reserve. In our lower table $m=3k+r$ with $0<r<k$. Decreasing $a$ slightly increases
$$
 c=\frac{ra+(k-r)b}{4ra+3(k-r)b}.
$$
This also ensures $L(v)/v>c$ at the original certified value for every sufficiently large admissible $v$.


### Results of the integer tests

| Table | $(m,k,a,b)$ | Legal words | Bound |
|---|---|---:|---:|
| Lower | $(204,60,35049,35512)$ | 6,718,464 | $29439/100000$ |
| Upper | $(136,40,4371,4448)$ | 1,990,656 | $3681/12500$ |

For the lower certificate $S=10^{17}$ and $F=10^{11}$. All $124848$ residuals vanish after correction, and $Fb^2-77R=83614641278070530304>0$ in the independent test. For the upper certificate the minimum legal sum is $1$ and the weighted total is $-1652436080103720$. Thus
$$
 \boxed{0.29439<\alpha<0.29448}.
$$
In particular, for every sufficiently large admissible $v$ the linear ratio exceeds $5/18+14951/900000$. By the [supplied cyclic theorem](base/README.md) the limiting advantage over cyclic orders is strictly greater than $14951/900000$.

The proof of the exact series does not use the numerical calculations. See [verified.txt](verified.txt) for the certificate replay. The two lemmas in [Local.lean](lean/Local.lean) verify the structure of the pair classes used in Section 2 and the vanishing of the annihilator in Section 4. The rest of the proof, including the application of the decomposition theorem, is on paper.

