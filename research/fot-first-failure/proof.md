# The first FOT failure, weighted covering proofs and a construction at 30

The unrestricted interval proved here is $6\le t_0\le30$. Section 8 gives the upper example. The lower end uses the nonempty-core convention below, and both ends are computer-assisted. Sections 2–3 prove sharp thresholds for two classes of pair assignments that come with a weight certificate, so those thresholds measure a proof method and not the conjecture itself. Section 5 gives an unrestricted asymptotic and finite lower bound, and §6 handles the small cases. Sections 4 and 7 show how parity and moving labels inside cores improve the construction. Computations use exact certificates or exhaustive searches. Run all main checks from this directory with `bash verify.sh` (allow 8 GB of memory).

We use the nonempty-core definition in [Patkós, §1](https://arxiv.org/html/2610.28029v1#S1). The underlying conjecture is due to [Frankl, Ota and Tokushige](https://doi.org/10.1017/S096354839700326X). A *part* is one of the $t$ nonempty edge classes of a finite intersecting $k$-uniform family of transversal number $\tau=t$. Its *core* $X_i$ is a chosen nonempty subset of every edge of that part. The cores are pairwise disjoint. Write $b_i=k-|X_i|$ and minimize $\sum_i b_i$ over all these choices, including $k$, to define $b(t)$. A failure means strict improvement over $\binom t2$.

## 1. Elementary operations

Every union of $s$ parts has $\tau=s$, by taking one point per core and, for the reverse inequality, completing any cover by one point per omitted core. Padding each core and its own edges with the same number of fresh points per part preserves cost and $\tau$. In a new cover replace each fresh point by an old point of its core, and old covers still work.

For two examples on disjoint sets with $s,t$ parts, take final uniformity $K$ sufficiently large. Pad the first to $K$, the second to $K-s$, and add to each edge of the second one independently chosen point from each first core, using all choices. Require all padded cores to have size at least $s+t$ and more than $K/2$. This ensures the classes remain separate. Cross intersections follow from the contacts. In a cover of size below $s+t$, the new contacts can avoid the cover, so it must already cover both padded systems on disjoint grounds, impossible. Thus
```math
b(s+t)\le b(s)+b(t)+st,\qquad
\Delta(s+t)\ge\Delta(s)+\Delta(t),\quad
\Delta(t)=\binom t2-b(t).
```
In particular $b(t+1)\le b(t)+t$, since $b(1)=0$, so $\Delta$ is nondecreasing. With §8 this gives $b(30+s)\le433+30s+s(s-1)/2$ for every $s\ge0$. This proves the threshold assertion, with $k$ allowed to depend on $t$, and gives the tournament bound by iteration. Equivalently orient every pair and let each edge contact the heads of its outgoing arcs with all choices available. When all cores have size at least $t$, a set of size below $t$ contains no core, so the free contacts can avoid it; hence it would have to meet every core, which needs $t$ points.

## 2. The class and the optimization

A natural generalization of [Patkós, Construction 3.1](https://arxiv.org/html/2610.28029v1#S3) assigns each unordered pair of parts **either** a directed arc **or** one shared ground point $p$. Thus each label $p$ carries an arbitrary simple graph $G_p$ of assigned pairs, with vertex set the endpoints. Graphs have disjoint edge sets, and may have overlapping vertex sets. Labels are outside all cores. Write $L_i$ for the incident labels and $N_p(i)$ for the neighbors of $i$ in $G_p$.

Every edge of part $i$ contains $X_i$ and must meet the core at the head of each outgoing arc. For each $p\in L_i$ it either contains $p$ or meets $X_j$ for **all** $j\in N_p(i)$. These rules guarantee intersection. Deletions $D\subseteq L_i$ are the incident labels absent from a given edge. They may be arbitrarily correlated. The cost of any such edge outside its core is at least
```math
o_i+|L_i|+\sum_{p\in D}d_{ip},\qquad
d_{ip}=\deg_{G_p}(i)-1,
```
where $o_i$ is the outdegree in arcs. Indeed all the required contacts are distinct and disjoint from the labels. In particular extra edge elements cannot invalidate the lower bounds below.

Use the following standard kind of sufficient covering proof, allowing rounding. Give each incidence a nonnegative weight $w_{ip}$ with $\sum_i w_{ip}\le1$ at every label, and choose $0\le\theta_i\le1$ with
```math
\sum_i(1-\theta_i)<1.
```
For each $S\subseteq L_i$ with $`w_i(S)=\sum_{p\in S}w_{ip}<\theta_i`$, some deletion in part $i$ must contain $S$. Call these the **rounded** conditions. The **unrounded** conditions require all $\theta_i=1$. We consider feasible FOT systems obeying the assignment and these conditions. This includes the linear block constructions (every graph a clique), and allows different weights within a block, different numbers of deletions, nonclique blocks, and arbitrary tournaments on uncovered pairs. The theorem concerns the specified cores and assignments. It makes no assumption that every feasible FOT system admits such an assignment or certificate.

Here is the exact optimization in this class. For fixed assignment and weights set
```math
B_i=\max\left(\{0\}\cup
\left\{\sum_{p\in S}d_{ip}:S\subseteq L_i,\ w_i(S)<\theta_i\right\}\right).
```
Then the minimum total cost for these data is
```math
\sum_i(o_i+|L_i|+B_i).
```
The lower bound follows from the required deletions and $d_{ip}\ge0$. To realize the bound, use all $D$ with total $d$ at most $B_i$, including the empty set. Retain all other labels, use one free contact per required core and fill any remaining slots from a private pool of at least $t+\max_i B_i$ points disjoint from labels and cores. Use all choices. For every $k\ge t+\max_i b_i$ with $k>2\max_i b_i$, set $|X_i|=k-b_i$, $b_i=o_i+|L_i|+B_i$. These give disjoint nonempty classes as above. If a cover $T$ has size below $t$, it cannot contain a whole core. For every core it misses, $w_i(T\cap L_i)\ge\theta_i$, since otherwise a deletion can avoid those labels and all free choices can avoid $T$. Each hit core uses at least one point, disjoint from labels. Hence $|T|\ge\sum_i\theta_i>t-1$, impossible. The reverse bound uses the cores. This realization is important because arbitrary extra elements or restrictions on free choices in a given family need not preserve the covering proof.

For comparison, without weights the exact cover test in the free-choice model with prescribed nonempty lists of deletions is
```math
\#\{i:S\cap L_i\text{ is contained in no listed deletion of }i\}\le |S|
\quad\text{for every set of labels } S.\qquad\text{(1)}
```
If it fails, take those labels and one core point per remaining part. Conversely any cover of size below $t$ has to hit every core outside the displayed set for its chosen labels. This test is used to distinguish restrictions of the theorem from restrictions of the original problem.

## 3. The sharp thresholds

**Theorem.** The smallest $t$ at which the rounded class contains a failure is 37. For the unrounded class it is 40. Both classes admit failures at every integer from their respective first failures onward.

### Attainment

On $\mathbb Z/37$ take all translates of the three sets
```math
\{0,21,34,35\},\quad\{0,22,28,33\},\quad\{0,12,20,30\}.
```
Their lists of unordered circular distances, sorted in each row, partition $1,\ldots,18$ (direct subtraction). Thus each pair occurs once, since translating a pair of fixed distance gives all 37 such pairs exactly once. Use one label per block, a clique on its four vertices. Each part sees 12 labels. Give incidences weight $1/4$. Take $\theta_i=3/4$ on three vertices and 1 on the others. Use exactly two deletions on each exceptional vertex and exactly three elsewhere, in all possible ways, and free contacts as above. Every set of weight below threshold extends to such a deletion. Total deficit is $3/4$. Costs are $12+2\cdot2=16$ and $12+2\cdot3=18$. Thus for every $k\ge55$,
```math
b(37)\le3\cdot16+34\cdot18=660<666.
```

For 40 use the one-dimensional subspaces of $\mathbb F_3^4$, and one label per two-dimensional subspace, incident to its contained points. There are $(81-1)/2=40$ points, each pair spans its unique line of $(9-1)/2=4$ points, and the other 39 points split into 13 triples through any given point. There are $40\cdot13/4=130$ lines. With weight $1/4$, threshold 1 and three deletions throughout, the cost is $`40(13+6)=760<780`$. This example was already public, as a side remark in a [benchmark answer by Claude-Fable-5.2](https://huggingface.co/datasets/MathArena/arxivmath-1026_outputs/viewer/default/train?row=196). The same three exceptions as above give cost 754 in the rounded class. Both work for all $k\ge59$. Adding vertices by arcs as in §1 preserves either class. The independent checker `check_design.py` checks all pairs, all prescribed deletion patterns, their contacts, costs and the weight certificates. The two examples without exceptions also explain the tie at 39 from merely retaining 39 parts at cost 19 each. In the uniform linear case of block size $a\ge2$, replication $r\ge a-1$ and $a-1$ deletions the average saving is $r(a-3)/2-(a-1)(a-2)$ by subtracting the incidence and deletion costs from the $r(a-1)/2$ pairs per vertex on average. For $a\le3$ this cannot be positive, for $a=4$ it requires $r\ge13$, and for $a\ge5$ it requires $r>2a+4/(a-3)$, hence $r(a-1)>39$.

### Reduction and local lemma

In minimizing the formula of §2 we can prune a leaf of $G_p$ by orienting its edge out of that leaf. Its label cost becomes an arc cost, its $d$ there was zero, and other costs cannot increase. Remove isolated vertices from the label and discard their incidences. Restrict the weights and retain the thresholds. The new maxima $B_i$ cannot increase because each tested set of remaining labels was tested before, with at least the current deletion costs. Iterate to minimum degree two. A remaining graph on three vertices is a triangle. Replace it by a directed cycle with the same base cost, again dropping incidences. We now have
```math
a_p=|V(G_p)|\ge4,\quad 1\le d_{ip}\le a_p-2,\qquad
\sum_{p\in L_i}(d_{ip}+1)\le t-1.
```
For these data put $D_i=\sum_{p\in L_i}d_{ip}$. Twice the saving of the formula over core contacts only is
```math
2\Delta_{\rm data}=\sum_i(D_i-2B_i)-\sum_p a_p.\qquad\text{(2)}
```
Indeed each assigned pair contributes two to the degree sum and each incident label costs one at each endpoint using it.

**Local lemma (finite, certified below).** Let $d_1,\ldots,d_r$ be positive integers, $n=\sum_h(d_h+1)$ and $D=\sum_h d_h$. Let $v_h\in[0,1]$ and $B\ge0$ be such that every subset with $d$-sum greater than $B$ has $v$-sum at least one. Put $A_h=\max(4,d_h+2)$. Then
```math
\begin{array}{ll}
D-2B\le\sum_h A_hv_h & (n\le38),\\
D-2B\le\sum_h A_hv_h-1+v_q & (n\le35,\ 1\le q\le r).
\end{array}\qquad\text{(3)}
```
The first also applies to empty lists. The second implies the first in its range when the list is nonempty.

### Global argument

Set $\delta_i=1-\theta_i$ and $v_{ip}=\min(1,w_{ip}/\theta_i)$, well-defined since all $`\delta_i<1`$. Every subset with $d$-sum $>B_i$ has normalized sum at least one, even after capping. Also $\sum_i\theta_i v_{ip}\le1$ on each label. In the unrounded case $t\le39$, sum the first inequality of (3) over parts and use $A_{ip}\le a_p$. This bounds the first sum in (2) by $\sum_p a_p$.

In the rounded case $t\le36$, draw a random index $J$, equal to $j$ with probability $\delta_j$, otherwise null. If $J=j$, use $D_j-2B_j\le D_j$. At each neighbor $i$ of $j$ use the second inequality of (3) marking their unique assigned label $p$. At all other vertices use the first inequality. With null index use the first everywhere. Write $N_p(i)$ only for graph neighbors, excluding arcs. Conditional on $J=j$, the $D_j$ terms at incident labels combine with the $-1$ terms at neighbors to give exactly $-1$ per label through $j$, since $d_{jp}-\deg_{G_p}(j)=-1$. Taking expectations gives
```math
\sum_i(D_i-2B_i)\le
\sum_p\left(a_p\sum_{i\in V(G_p)}\theta_i v_{ip}
-s_p+\sum_{i\in V(G_p)}v_{ip}\sum_{j\in N_p(i)}\delta_j\right),
\qquad s_p=\sum_{j\in V(G_p)}\delta_j .
```
For every incidence the inner sum is at most $s_p-\delta_i\le s_p(1-\delta_i)$ since $s_p\le1$. Thus the positive correction is at most $s_p$, giving the desired bound in (2). This argument allows a single large deficit as well as many small ones.

### Exact certification of (3)

The verifier `check_local.py` enumerates nondecreasing positive lists of total $\sum(d_h+1)\le38$ by appending every next permissible integer. We may lower $B$ to the greatest attainable subset sum at most $B$, since the hypotheses are unchanged. The set of these sums is built by starting from zero and at each step adjoining all previous sums plus the new entry. Nonpositive right-hand targets for the lower bounds on weighted sums are automatic.

For a fixed profile group equal $d$'s into types $x_j$ with multiplicities $c_j$. For the marked inequality first try the stronger inequality without the $+v_q$ on the right. If that fails, split off one marked copy as a singleton type, for each different mark value. Write $y_j$ for the average $v$ on each type. Each tuple of integers $0\le u_j\le c_j$ with $\sum x_j u_j>B$ gives
$\sum u_j y_j\ge1$ by averaging the subset constraints with these counts. The target is $\sum L_j y_j\ge R$, where $L_j=c_j\max(4,x_j+2)$, increased by one on the marked singleton when used, and $R=D-2B$ or $D-2B+1$.

A sufficient certificate consists of nonnegative integers $m_u$ and a positive denominator $M$ with
```math
\sum m_u\ge MR,\qquad \sum m_u u_j\le ML_j\quad\text{for all }j.
```
Multiply the averaged constraints by $m_u$ and use nonnegativity. The simplex routine in `prices.py` only proposes certificates. The verifier checks the tuples, denominators and both inequalities using integers, so the floating-point search, its choice of a subset of columns, and its optimality are immaterial. No solver or downloaded data is required. In particular each invocation reconstructs and checks the certificates in memory.

```text
systemd-run --user --scope -q -p MemoryMax=8G python3 -B check_local.py
used marked tests (2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2) 4
used marked tests (2, 3, 3, 3, 3, 3, 3, 3, 3) 6
profiles 26014 rounded rows 148318 marked reevaluations 3 unrounded extra rows 137501
```

This completes the class theorem. Equation (1) can in principle hold without either weight certificate. Also, for general families a pair may intersect by different labels on different edges or rely on contacts sharing the same point of a third core.


## 4. An unrestricted failure at 36 by parity and enlargement of one core

Let $`V=\{0,\dots,35\}`$, with first half $`A=\{0,\dots,17\}`$. Partition $V$ into four consecutive intervals of length nine. Add $s$ modulo nine within each interval simultaneously for $`0\le s<9`$ to each starter below.
```text
 0  1  9 11        18 19 27 29
 0  2 18 21         0  3 23 35         0 12 22 26
 0 16 24 29         9 12 25 18         9 10 21 27
 0  4 31 34         9 13 33 34         0 14 33 28
```
The 99 resulting four-sets each meet $A$ evenly. Each vertex occurs 11 times and no pair repeats. These finite assertions are checked by direct loops in [check36.py](check36.py). Thus the graph of uncovered pairs has degree $35-3\cdot11=2$ everywhere. Orient its cycles cyclically. Use one label per four-set as in §2, with all six pairs. Let $h=0$, $j=18$, and set
```math
c_h=1,\quad c_j=3,\quad c_i=4\text{ otherwise}.
```
Use all deletions of exactly $c_i-1$ labels at vertex $i$, contacting the other three vertices on each deleted block and the one outneighbor on the leave. Keep every other incident label. Before enlarging any core the costs are $11+1+2(c_i-1)$, i.e. 12, 16 and 18 respectively. For any $k\ge54$ take original disjoint cores $Y_i$ of size $k$ minus the corresponding cost. Use one point per required contact in the original cores, in all combinations. Each $Y_i$ has size at least 36 and more than $k/2$, giving nonempty disjoint parts. The pair rules give intersection. Since no edge in part $h$ deletes a label, we may designate $X_h=Y_h\cup L_h$ and $X_i=Y_i$ for all other parts, without changing any edges. The designated cores are disjoint, giving
```math
b(36)\le 12+16+34\cdot18-11=629<630.
```

For the covering proof use the original cores. Given a cover of size below 36, let $S$ be its labels and $U$ the indices of original cores missed. Then $|U|\ge |S|+1$. For $i\in U$ we must have $|L_i\cap S|\ge c_i$, because otherwise all of these labels can be deleted at once and every contact can avoid the cover. Consequently
```math
4|S|\ \ge\ \sum_{i\in U}|L_i\cap S|\ \ge\ \sum_{i\in U}c_i\
\ge\ 4|U|-4\ \ge\ 4|S|.
```
Equality forces $h,j\in U$, zero incidences outside $U$, and exactly $c_i$ incidences inside it. The total on $A$ is then $4|A\cap U|-3$, odd, contradicting evenness on each label. One original core point per part suffices conversely. The checker also verifies every deletion pattern, the arc orientations, costs and the deficit and parity identities. [find36.py](experiments/find36.py) is the small exact-cover search for the nine mixed starters, using pair orbits under simultaneous translation. The verification is independent of that search.

Two features distinguish this from the weighted theorem. Uniform quarter weights here would lose a full unit across the thresholds, so the equality case needed separate analysis. After enlargement the labels incident with $h$ are part of a core and can mediate intersections between two other parts.


The same core enlargement gives a useful improvement to both design examples in §3 outside the class. Set $c_h=1$ at a single vertex and 4 elsewhere, always retaining its labels. The rounded argument with weights $1/4$ gives the correct covering number before enlargement, since the deficit is $3/4$. Adjoin all labels through $h$ to its designated core, without changing any edges. Its cost becomes zero. This gives $b(37)\le36\cdot18=648$ and $b(40)\le39\cdot19=741$ for the same ranges of $k$, also checked by [check_design.py](check_design.py).

## 5. An unrestricted lower bound by sampling representatives

This section uses no pair assignments. Some letters change meaning from §2: here $d_i$ is the cost of a part and $B_m$ a prefix sum of costs, while in §2 $d_{ip}$ is a label degree and $B_i$ a largest deletion cost. The letters $A,B,C$ also differ between sections; in §8 they are colors and the three extra parts. Compare [Patkós, §2, Theorem 2.2 and the remark following it](https://arxiv.org/html/2610.28029v1#S2), with proved leading coefficient $2/3^{3/4}$ and a reported further bound with coefficient 1.09.

Sort the costs $d_1\le\dots\le d_t$ (here $d_i=b_i$), with prefix sums $B_m$. For $1\le r\le m\le t$ set
```math
H_{m,r}(j)=1-\frac{\binom{m-j}{r}+j\binom{m-j}{r-1}}{\binom mr},
\qquad
\rho_{m,r}=\max_{1\le j\le m}\frac{H_{m,r}(j)}{rj/m}.
```
Use zero for out-of-range binomial coefficients. Whenever $r>d_i$ and $m\ge2$, the finite bound is
```math
i\le r+\frac{rB_m}{m}
\left(\rho_{m,r}+\frac{r-1}{m-1}+\frac{1}{r-d_i}\right).\qquad\text{(4)}
```

**Proof.** Fix one edge $E_a=X_a\cup P_a$ from each of the first $m$ parts, with $P_a$ outside its own core. Choose $R$ uniformly among $r$ of these indices. Let $T$ consist of the points belonging to at least two sampled **full edges**. Points repeated among the petals $P_a$ have expected count at most $\rho_{m,r}rB_m/m$, by summing $H_{m,r}(j)$ over the points of petal multiplicity $j$. Every other point of $T$ lies in a sampled petal and in another sampled core. There are at most $B_m$ petal incidences with another of the first $m$ cores, each selected with probability $r(r-1)/(m(m-1))$. This gives the first two contributions inside parentheses.

Hit each selected core once, costing at most $r$. If an edge of an unselected part $h\le i$ misses $T$, it has to meet all $r$ sampled edges in distinct points. At most $d_i$ of these points are outside $X_h$. Thus at least $r-d_i$ sampled petal incidences are in $X_h$. The number of such exceptional indices is at most $\sum_{a\in R}d_a/(r-d_i)$ by disjointness. Add one core point for each. This covers the first $i$ parts, so the expectation of this upper estimate is at least $i$, proving (4).

### Asymptotic estimate

Let
```math
\alpha=\max_{x>0}\frac{1-(1+x)e^{-x}}x.
```
For $r\to\infty$, $r/m\to0$,
```math
\rho_{m,r}\le\alpha+O(1/r+r/m).\qquad\text{(5)}
```
Indeed put $x=rj/m$. For $x\ge4$ the quotient is at most $`1/4<\alpha`$ (test $x=2$ in the maximum). For $`0<x<4`$, for sufficiently large parameters the probability of no sampled occurrence is
$\prod_{\ell=0}^{r-1}(1-j/(m-\ell))$. Its log is $-x+O(xr/m+x^2/r)$ by the Taylor bound for $\log(1-u)$ on $0\le u\le1/2$. The ratio of the probability of one occurrence to that of zero is $rj/(m-j-r+1)\ge x$. Thus $H_{m,r}(j)\le1-(1+x)e^{-x}+O(x(r/m+1/r))$, proving (5).

**Theorem.** For the original unrestricted problem,
```math
b(t)\ge \frac{2}{3^{3/4}\sqrt{\alpha}}\,t^{3/2}-O(t^{5/4}).
\qquad\text{(6)}
```
The coefficient is greater than $1.60$. The maximum occurs at the positive root $u$ of $e^u=1+u+u^2$. Uniqueness follows since $(e^u-1-u)/u^2$ is strictly increasing from $1/2$ to infinity by its power series. Differentiation gives $\alpha=u/(1+u+u^2)$. In particular $u>1.79$ (sum the exponential series through degree 12 at $1.79$ and bound the remaining tail by its first term times $`1/(1-1.79/14)`$). Consequently $`\alpha<0.299`$, sufficient for the numerical claim.

**Proof.** Take $m=\lceil t^{3/4}\rceil$ and $c=d_m/\sqrt t$. If $c\ge2$ the last $t-m+1$ costs suffice. Otherwise, $B_m\le cm\sqrt t$. For all $d_i\le 10\sqrt t$ take $r=d_i+\lceil t^{1/4}\rceil$ in (4), permissible for sufficiently large $t$. By (5),
```math
\frac it\le\alpha c\,\frac{d_i}{\sqrt t}+O(t^{-1/4})
```
uniformly. If $c\le1/4$, all $i\ge 9t/10$ must have $d_i>10\sqrt t$ and all $i\ge t/2$ have $d_i>6\sqrt t$ for sufficiently large $t$, already enough. For $`1/4<c<2`$, we can use a larger fixed cutoff, say $20\sqrt t$, in exactly the same argument. Beyond this cutoff $d_i/\sqrt t\ge (i/t)/(\alpha c)$ is automatic since $\alpha>1/4$. Therefore for $i\ge m$ we have
```math
d_i/\sqrt t\ge\max\{c,(i/t)/(\alpha c)\}-O(t^{-1/4}).
```
The omitted $m-1$ terms of the bounded right-hand function cost $O(t^{-1/4})$ in the average. Sum by right endpoints and bound by the integral over $[0,1]$. For $\alpha c^2\ge1$ the integral equals $c\ge1/\sqrt\alpha$. Otherwise it equals $(\alpha c^3+1/(\alpha c))/2$. Minimizing over positive $c$ gives $2/(3^{3/4}\sqrt\alpha)$, proving (6).

### Explicit bound on the savings at every finite t

Here is one way to turn (4) into a bound with no asymptotic error or unspecified constants. Take any $2\le m\le t$ and try each $a=0,\ldots,t-1$ for $d_m$. A minimizing family can be assumed to have $d_t\le t-1$ since $B_{t-1}\ge b(t-1)$ and §1 gives the reverse constraint on the last cost. For each $i$ let $l_i(m,a)$ be the least integer $z\in[0,t-1]$ with
```math
i\le r+ra\left(\rho_{m,r}+\frac{r-1}{m-1}+\frac1{r-z}\right)
\quad\text{for all }z<r\le m.
```
Assign infinity if none exists. In addition, if $(z+2)\le m$, require $i\le(z+2)a$. Indeed the union of one petal from each of the first $z+2$ parts hits every edge of the first $i$ parts when $d_i=z$, since otherwise that edge would meet $z+2$ distinct cores (the argument of [Patkós, Lemma 2.1](https://arxiv.org/html/2610.28029v1#S2)). We may require $z\ge a$ for $i\ge m$ and $z\le a$ for $i\le m$. Then
```math
\Delta(t)\le\binom t2-\max_{2\le m\le t}\min_{0\le a<t}\sum_{i=1}^t l_i(m,a).
\qquad\text{(7)}
```
In fact for the actual $a$, every $d_i$ passes the tests. Using just a subset of $m$'s also works. The algorithm below gives another bound using prefix information. One may take the better of the two. No optimality among possible lower bounds is claimed.


### A stronger finite inequality and computation

For $z\ge0$ let $q_z$ be the number of costs at most $z$. Choose $z+2\le r\le m$, $s=r-z$ and $N=\binom mr$. For each $1\le j\le m$ put $n_0=\binom{m-j}{r}$, $n_1=j\binom{m-j}{r-1}$, $`n_* =j\binom{m-j-1}{r-2}`$ if $`j<m`$, zero otherwise. Then
```math
q_z\le C(m,r,z) B_m,\quad
C(m,r,z)=\max_{1\le j\le m}
\frac{s(N-n_0)-(s-1)(n_1-n_*)}{sjN}.\qquad\text{(8)}
```
Use the same $T$ as in (4). It already hits all edges of each selected low-cost part. Indeed if $X_h$ misses $T$ and $h\in R$, no other sampled petal hits $X_h$, so a surviving edge in that part would need $r-1>z$ other points. For unselected low-cost parts with a surviving edge, at least $s$ distinct points of their core have sampled petal multiplicity one. Charge $1/s$ per such point to pay for an extra core point. At a point of multiplicity $j$ among the $m$ petals, zero sampled occurrences cost nothing, at least two cost one, and one occurrence costs at most $1/s$ unless the point's core is also selected, when it costs one. At most $`n_*`$ selections have this last coincidence by the disjointness of the cores and the fact that a point in a core is absent from its own petal. This gives (8) by expectation and the subfamily property. For fixed $m,r$ this improves the test in (4) when $s\ge2$, and includes the petal union test at $m=r=z+2$.

[finite.py](finite.py) uses (8) for all such triples and the elementary constraints on sorted costs. Here are details justifying the algorithm. Test whether $B_t\le W$ is possible for a minimizing family, initially bounding $B_j$ above by $U_j=\lfloor jW/t\rfloor$ by monotonicity of averages. Take the minimum upper estimates for $q_z$ from (8) using $U_m$, rounding down, and propagate smaller upper bounds back to smaller $z$. Set $e_j$ to the least $z$ with that upper bound at least $j$, so $d_j\ge e_j$. Use $q_{t-1}=t$. Forward lower estimates for $B_j$ follow from $B_j\ge B_{j-1}+e_j$ and previously proved lower bounds for $b(j)$ when $`j<t`$. Also tighten each $U_j$ using
```math
B_j\le\min\left\{U_{j+1}-e_{j+1},\ \frac{jU_{j+1}}{j+1},\
\frac{W+(t-j)U_{j-1}}{t-j+1}\right\}.
```
The last follows since the suffix costs are at least $B_j-B_{j-1}$. Repeat until a contradiction or no change. All tests are monotone in the proposed budget (a larger input gives weakly larger upper estimates and weakly smaller lower estimates at each sweep). The search retains the first budget not excluded, which is a lower bound regardless of attainability. For the early exit in the maximum over $j$, every future numerator divided by $sN$ is at most one. Initialization uses §6 below.

The following outputs certify explicit upper bounds on $\Delta$. For arbitrary $t\ge40$ use the same recursion through $t$, or (7) for a simpler expression. The asymptotic upper bound on $\Delta$ follows by subtracting (6) from $\binom t2$.

| $t$ | lower bound for $b(t)$ | upper bound for $\Delta(t)$ |
|---:|---:|---:|
| 36 | 209 | 421 |
| 40 | 249 | 531 |
| 50 | 362 | 863 |
| 60 | 489 | 1281 |
| 80 | 789 | 2371 |


## 6. Unrestricted small cases by finite refutation

We obtain $b(1),\ldots,b(5)=0,1,3,6,10$ respectively and $14\le b(6)\le15$. The equality for five was stated by FOT, whose [§4](https://old.renyi.hu/~pfrankl/j82.pdf#page=10) works out only one of the five cases. The computation here treats every case independently. Run the following locally, with assertions enabled as in the script.
```sh
systemd-run --user --scope -q -p MemoryMax=8G bash verify_small.sh
```

### Reduction and the edge oracle

The upper bounds follow from §1. Two disjoint cores alone do not intersect, giving the case $t=2$. For each test of a lower bound $b(t)\ge D+1$, a counterexample may be assumed to have total cost exactly $D$. Pad cores first as in §1, then shrink designated cores without changing edges to add any needed units of cost. Reorder the costs. Every prefix of length $`u<t`$ must have sum at least $\binom u2$ by §1 and the preceding cases. In particular $d_t\le D-\binom{t-1}2$. This gives the profiles in the tables below.

It suffices to give a finite branching proof. At a node we have observed some edges of the putative family, recorded as a part index and the full petal, the set of $d_i$ points outside its own core. A named point carries one of $t+1$ colors recording its core or absence from all cores. An edge of part $i$ automatically hits an observed edge from part $j$ if $i=j$ or the observed petal has a point in $X_i$. In every other case the new petal must meet the observed petal or $X_j$. This includes intersections inside a third core.

An ordinary query selects a set $S$ of named points and $|S|+1$ distinct parts. Some edge in those parts avoids $S$, by §1. Branch over every possible part and petal of such a witness that meets all observed edges. Its old points are a subset of the named points outside $S$ and its own core. Its fresh points are described by a multiset of colors other than its own core, giving distinct new names even on a repeated color. Up to renaming, this includes every actual extension. No assumption about available core sizes is needed, since allowing extra choices can only enlarge the tree. A query with no extensions refutes a node. Query choice does not affect soundness.

[check_small.py](check_small.py) directly enumerates these possibilities. For each trial subset of old points the remaining unhit edges each require a fresh point in their part's core, with a single point sufficient for all requirements of that color. The code fills unused slots with every multiset. For a query it deducts parts already certainly covered from the number of further parts needed, skips those already witnessed to have a disjoint edge, and chooses enough of the remaining parts to minimize the number of branches. All children are recursively checked. The following node counts include leaves.
 
| $t$ | sorted profiles, in order | nodes |
|---:|---|---|
| 3 | 011 | 3 |
| 4 | 0122, 1112 | 6, 13 |
| 5 | 01233, 02223, 11133, 11223, 12222 | 241, 342, 37, 131, 620 |

### Additional rules at six

A prefix is called closed if all its edges lie in the union of its own cores. The empty prefix is closed. If the first $p$ parts are closed, every later edge has at least $p$ petal points in these cores, since those points have to cover the prefix. A next part of cost $p$ therefore gives a closed prefix of length $p+1$. This handles the initial consecutive costs $0,1,\ldots$.

A contact query chooses $j$, a set $S$ of zero or one named points, and $d_j+|S|+1$ other parts. Some edge there must avoid $S$ and touch $X_j$. Otherwise $S$ together with the petal of any edge in $j$ would cover that many parts, impossible. This query is checked by the same branching with an additional requirement to touch $X_j$.

[check_six.cpp](check_six.cpp) uses both rules. Here are implementation details for verifying the completeness of its enumeration.

1. The first $n+1$ bit positions represent fresh points of the indicated colors, the rest named points. Each unhit observed edge gives a mask of allowed points that would hit it, including the fresh bit of its core. The routine called `hit` chooses an unhit mask and branches on the first available bit of that mask used in a solution, excluding earlier bits of the same mask on later branches. When all masks are hit the selected bits are a generator. Represent repeated fresh colors just once at this stage. Every feasible petal contains some generator because the mask conditions only need presence, and the recursion stops on hitting them all. If all slots are used, the prefix constraint is already checked.
2. The query tests use scores only to decide which parts and requirements to try. A zero count for avoiding $S$ is justified by a hit core or absence of any disjoint generator. For a contact query with $j$ outside the closed prefix, parts inside that prefix cannot help. In any other part a generator may already meet $X_j$, or it needs a free slot to do so. After reserving that slot the petal must still be able to put $p$ points in the closed prefix. These necessary checks explain every zero in the contact test. Skipping a query or a part with a recorded witness cannot cause a false refutation, since the query actually used must itself include the stated number of distinct parts counting the certified zeros.
3. For a chosen contact query the masks are regenerated with the mandatory contact included. For either type of query, each disjoint generator is instantiated with new names for fresh bits. The remaining slots are filled by `expand` from the allowed old and fresh points excluding $S$ and used old points. A fresh color remains available after use, so this step includes all multisets. Newly allocated names are distinct. The exact prefix and contact requirements are checked before recursion.
4. A missing generator, a forced impossible query, or exhaustion of all children refutes the node. Resource exhaustion and failure to find a query do **not** count as proof. The bit and depth bounds are checked by assertions. For these runs there are fewer than 64 bits and at most three spare slots, so even the scores fit signed 32-bit integers (at most $\sum_{h=0}^3\binom{63}{h}$ distinct generators per part, with a single empty generator possible and lower weights for larger sizes).

The five profiles at total 13 and the complete node counts are

| profile | 013333 | 022333 | 112333 | 122233 | 222223 |
|---|---:|---:|---:|---:|---:|
| nodes | 199116 | 36169 | 9870 | 288376 | 16166 |

### Six excluded profiles at total 14

The same search using only ordinary queries checks closure of particular profiles. [tight.cpp](tight.cpp) starts by specifying one edge with a point of the neutral color, then enumerating its remaining fresh colors. A point outside the cores of a prefix is neutral in the test on that prefix alone, even if it belongs to a core in a later part. It is enough to try one index per distinct cost outside the automatically closed prefix, by symmetry. Indices start at zero.

| profile | tested indices | nodes respectively |
|---|---|---|
| 111 | 0 | 3 |
| 0222 | 1 | 22 |
| 1122 | 0, 2 | 17, 23 |
| 12223 | 0, 1, 4 | 1952, 45888, 4784 |
| 22222 | 0 | 962 |

Thus these prefixes are closed. By appending costs equal to the current closed length and ruling out a later cost smaller than that length, this eliminates 012344, 022244, 111344, 112244, 122234 and 222224. The remaining profiles are **013334, 022334, 023333, 112334, 113333, 122333, 222233**. No claim of existence is made for any of them.


## 7. Using labels as core elements gives $t_0\le33$

Here a label can do two jobs. An active part uses it to meet other active parts and to meet the entire edge class of a further part whose core contains the label. The proof of covering has to account for this double use.

### One additional part

First, a construction on 35 parts. Take 27 vertices $\mathbb F_3^3$ and seven more vertices called the hole. Form 27 blocks by translating $`\{0,e_1,e_2,e_3\}`$, for the standard basis vectors. Its six pairs have different directions, so the translates cover exactly the pairs of those six directions once each. Assign the remaining seven of the $(27-1)/2=13$ directions bijectively to the hole vertices. For each such direction take its nine affine lines, adjoining the assigned vertex to each. This gives 90 four-sets, each ordinary vertex on 11 blocks and each hole vertex on nine. Every pair except the hole pairs occurs once. Orient the hole pairs cyclically with outdegree three (residues $+1,+2,+3$ modulo seven).

Choose the untranslated block as a set $C$ of four distinguished vertices. Assign one label per block. The 41 labels of blocks meeting $C$ belong to the core of an additional part, whose only edge is its whole core of size $k$. All active cores are disjoint from all labels and from this extra core. Set $c_i=5$ on $C$, $4$ elsewhere. Use all $(c_i-1)$-subsets of the incident labels as deletions. Each edge consists of its active core, its undeleted incident labels, a free contact in every other active core on a deleted block, and one in each outgoing neighbor's core. Each part outside $C$ has four labels of the additional core by pair uniqueness and the absence of a hole vertex in $C$. Inside $C$ all 11 labels are of that core. Thus every edge meets the additional core, and the usual pair rules give intersection among active parts. The active costs are 19 on $C$, 17 on the other 23 ordinary parts, and 18 on the seven hole parts. This gives $`b(35)\le593<595`$ for all $k\ge54$, with each active core of size $k$ minus its cost. All cores exceed $k/2$, and the smallest is at least 35.

For any putative cover below size 35, let $S$ be the labels it uses. An active part missed on its core needs $c_i$ labels by the free-choice argument. Thus at most $|S|$ active parts can miss their core. If $S$ hits the extra core, the bound is strict. Equality would force every label incidence into parts missed on their cores, each with exactly four hits, excluding all of $C$. But some selected label meets $C$. Hence in this case the active core points and labels alone cost at least 35. Otherwise one more point is needed for the extra core, with the same conclusion. [check35.py](check35.py) verifies the finite data.

### Two additional parts

For 33 parts use a packing on vertices $0,\ldots,30$ with hole $24,\ldots,30$. The following data give a short specification. Use the permutation $g$ adding one cyclically within each consecutive triple of the first 24 vertices. Take the following six four-sets and their images under $g$ and $g^2$.
```text
9 8 12 0    18 4 16 22    14 0 19 21    10 8 16 3    9 14 20 17    1 8 21 4
```
Use two lists of triples
```text
3 9 22    5 10 20    0 4 13    1 11 15    14 16 23    7 18 21    6 12 19    2 8 17
3 13 17   10 14 22   4 7 12    0 5 18     8 11 20     1 9 23     6 16 21    2 15 19
```
For each list $u=0,1$, each triple $P$ in it and $s=0,1,2$, adjoin $24+3u+s$ to $g^sP$. Finally adjoin 30 to each of the eight consecutive triples. Number the 74 blocks starting at 0, with the exponent changing fastest in each of the first two steps. The blocks and labels have the same indices. Set
```math
\begin{split}
A={}&[0,8]\cup[18,29]\cup[48,50]\cup[54,56]\cup[60,65]\cup\{68,70,71,73\},\\
C={}&\{2,3,5,8,10,12,13,20,22,23\},
\end{split}
```
where intervals are inclusive integer intervals. Use extra parts $a,b$ with cores of sizes $k,k-1$ containing the 37 labels in $A$ and the 37 remaining labels respectively. Fill the cores with private points. The edge of $a$ is its core. Part $b$ uses its whole core and any one point of $X_a$. Use all such choices.

All non-hole pairs and only those pairs occur exactly once, with "non-hole" here meaning at least one endpoint outside the hole. The first 24 vertices have ten labels, five of each color. Each hole vertex has eight, four of each. Use $c_i=5$ for $i\in C$, $4$ for the other active parts. Use the active construction above including the cyclic hole tournament. At least one label of **each** color survives every deletion. This verifies all intersections. For any $k\ge51$ take active cores of size $k$ minus the cost, disjoint from each other and from the two additional cores. All cores have size at least 33 and strictly exceed $k/2$, so the parts are separate. The total is
```math
b(33)\le 0+1+10\cdot18+14\cdot16+7\cdot17=524<528.
```

**Cover certificate.** For a cover of size below 33 let $S$ be its labels, $m=|S|$, $u$ the number of active parts missed on their cores, and $f$ the number of colors represented in $S$. Each extra part must be hit on its core since the free point of $X_a$ can avoid the cover. Thus the cost is at least $31-u+m+2-f$, giving $u\ge m+1-f\ge m-1$. Each missed active part needs at least $c_i$ labels. Hence $u\le m$. The cases $m=0,1$ are impossible directly since no active part can be covered by so few labels and $f\le m$.

For $m\ge2$, any pair of labels shares at most one vertex. Counting pairs of selected labels at missed active parts gives
$\binom m2\ge6u\ge6(m-1)$, hence $m\ge12$. There are at most $4m-4u\le4$ units of incidence left after counting four at each missed part. Every touched vertex of $C$ costs at least one such unit, whether its core was hit or missed. So does every other touched vertex with fewer than four selected labels. Put all these exceptions in a four-set $E$, padding arbitrarily. Then $S$ avoids every label through $C\setminus E$, and every touched vertex outside $E$ has degree at least four in $S$.

The last finite check in [check33.py](check33.py) tries every one of the $\binom{31}{4}=31465$ sets $E$. Start from all labels except those through $C\setminus E$. Whenever a vertex outside $E$ has fewer than four remaining labels, remove all its incident labels. By induction no deletion can remove a member of $S$. In every case fewer than 12 remain, impossible. The same script checks the pair and color assertions on the explicit data in [data31.py](data31.py), every one of 4172 active deletion patterns, and the costs. As throughout, one point in each core suffices. This proves the asserted covering number for every indicated $k$.


### A companion example on 34 parts

Use the same two extra parts, with 32 active vertices in two intervals of size 16. Translate each of the following five starters by all 16 shifts simultaneously within the two intervals, numbering the blocks in starter order with shifts increasing from zero.
```text
0 10 11 20    0 16 17 30    0 14 21 27    0 9 13 31    0 19 24 28
```
Assign color A when the shift modulo four belongs to the corresponding pair
$(0,1),(0,3),(0,1),(0,1),(2,3)$, and color B otherwise. The uncovered pairs are exactly the opposite pairs inside the two intervals. Orient each from the smaller endpoint to the larger. Use $`C=\{1,5,10,12,13,17,20,22,24,28,30,31\}`$. Every vertex has five labels of each color. The same deletion rule and proof apply, with 32 in place of 31 and the same bound of four exceptions. [check34.py](check34.py) checks these data with the preceding verifier, including all 35960 exception sets. For $k\ge53$ the cost is
$`32\cdot16+2\cdot12+16+1=553<561`$.

## 8. Three extra parts and a failure at 30

**Theorem.** For every $k\ge48$ there is an example with 30 parts and total cost 433. In particular $t_0\le30$.

Use 27 active parts indexed by $\mathbb F_3^3$, encoded as $9x+3y+z$. Use the following 63 blocks as labels, with shifts in the vector space (digitwise modulo three).
* Color A consists of all translates of $`\{0,1,3,9\}`$.
* Color B consists of all translates of $`\{0,4,14,24\}`$.
* Color C consists of all distinct translates of $`\{0,17,22\}`$.

These are respectively 27 four-sets, 27 four-sets and nine triples. Each pair of vertices occurs in precisely one block. This follows also by listing the six directions in each four-set and the one direction of the triple, all different. Each part sees four A labels, four B labels and one C label. The incidence claims are checked directly in [check30.py](check30.py).

Make three extra parts $A,B,C$ with disjoint cores of sizes $k,k-1,k-2$, each containing all labels of the corresponding color and otherwise private. Use a transitive tournament on them, each edge consisting of the core and one point of each earlier core with all choices. These parts cost three in total.

Partition the active vertices into two distinguished sets $F,M$ and the remaining ordinary vertices. Take
```math
F=\{4,10,12,14,17\},\qquad M=\{7,11,13,19,22\}.
```
Choose private active cores $X_i$ disjoint from all other cores and labels. They have sizes $k-d_i$, with the following costs and deletion rules.
 
| part | $d_i$ | allowable subsets of the nine incident labels to delete |
|---|---:|---|
| ordinary (17 vertices) | 15 | every subset of size at most three |
| $i\in M$ (5 vertices) | 17 | also every four-subset except the four A labels or the four B labels |
| $i\in F$ (5 vertices) | 18 | every subset of size at most four |

For each allowed deletion take the core and all remaining incident labels. For each deleted block contact every other active vertex on the block. For each color no longer represented contact its extra core. Each contact is one freely chosen point of the indicated core. Fill remaining slots to size $k$ from a private pool of 50 fresh points per part. Use all choices independently. When $r$ labels are deleted and $e$ of them are of color C, the active contacts number $3r-e$. We need $e$ contacts for C and at most one more for A or B, the latter only in $F$ when deleting all four of a color. Thus the slots used outside the core before filling are $9+2r$ plus at most that additional one. The chosen costs suffice. Core sizes are at least 30 and greater than $k/2$, so edge classes are disjoint. Intersections follow by the unique common block or an active contact, by a retained label or extra contact for an active and extra pair, and by the tournament among extras. The total is
```math
17(15)+5(17)+5(18)+3=433<435.
```

### Covering proof

Suppose $T$ of size at most 29 covers. Write $S$ for its labels, $m=|S|$, and $f$ for the number of colors in $S$. Every contact and every filling point can be chosen outside $T$, since $|T|\le29$, every active core has at least $k-18\ge30$ points, the extra cores have at least $k-2\ge46$, and each pool has 50 points, of which at least 21 remain for at most 9 filling slots. Hence the three extra cores must be hit. Write $S_i=S\cap L_i$. Say a vertex is counted if $S_i$ is **not** deletable. If it is deletable and $T$ misses its core, the edge deleting exactly $S_i$ can avoid $T$ by these free choices, impossible. The points of $T$ split into the $m$ labels, points of active cores, and other points. Active cores contain no labels, so the $27-u$ or more hits on them are separate from the labels. A label lies in its color's extra core and counts as a hit on it, so only $3-f$ further points are charged for the extra cores. Thus with $u$ counted vertices we have
```math
29\ge m+(3-f)+(27-u),\qquad u\ge m+1-f.
```
For $m=0,1$ this is impossible, so $2\le m\le29$. A vertex is counted for five or more hits, and for four hits just when ordinary or in $M$ with all four hits in A or all four in B. Define the loss
```math
W=|S\cap C|+\sum_{i=0}^{26}\left(|S_i|-4\,{\bf1}_{i\ \mathrm{counted}}\right).
```
Each term is nonnegative, and each label has four incidences except that C labels have three. Therefore $W=4m-4u\le4(f-1)\le8$.

[check30.cpp](check30.cpp) rules out all such $S$ with exact integer operations. It reads only the vertex types and incidence rows emitted by the Python checker. Here are the complete pruning rules.
 
1. A node has fixed some labels in or out of $S$ and has closed some rows by fixing all their labels. The initial node has no decisions. Discard nodes with more than 29 labels in or more than 61 out. Begin a lower bound with the exact row losses of closed rows and the number of C labels already in.
2. For an open row let $a$ be the number already included, $b$ the maximum still possible. The loss if uncounted is at least $a$. If $b\ge5$, we also allow the candidate $\max(5,a)-4$. If $a\le4\le b$, allow zero for ordinary rows, and for rows in $M$ when some color A or B contains all included labels of the row and none of its four labels in that row have been excluded. Use the minimum of the applicable candidates. These are lower bounds for all completions regardless of dependence between rows. Add these minima and prune above eight.
3. Choose an open row (the priority affects only speed). Try every submask of its still undecided labels as the ones to include, fixing the rest out. Update the running bound by substituting the actual row loss for its minimum and adding newly selected C labels. Other minima cannot decrease on restriction, so pruning above eight remains sound. Recurse with that row closed. At a terminal all 63 labels are decided and the assertion checks $W>4(f-1)$ using the actual color count.

The following run reports 4760 allowed patterns over active parts, 37341942 search nodes and 1961 terminal tests. Both programs require assertions to be enabled.
```sh
systemd-run --user --scope -q -p MemoryMax=8G bash -c '
  set -eo pipefail
  export TMPDIR="$PWD"
  g++ -std=c++20 -O3 -o check30 check30.cpp
  python3 -B check30.py | ./check30'
```
This excludes every smaller cover. One point per core is a cover of size 30. No enumeration of the free contacts, nor a cutoff on $k$, is used.

