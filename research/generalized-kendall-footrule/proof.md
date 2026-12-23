# Cancellation in the generalized Spearman footrule

## Statement and conventions

Ravi Kumar and Sergei Vassilvitskii, [Generalized Distances between Rankings](https://archives.iw3c2.org/www2010/proceedings/www/p571.pdf#page=6), WWW 2010, p. 576, immediately after Theorem 17, write

> We conjecture that $`K^* \le F^*`$, but proving that remains an open problem.

**The printed prefix formula fails this comparison under either reading of the inverse.** It already fails with unit effective weights and a two-class item metric on a complete ranking. Sections 1–2 give the disproof and an infinite family. Section 3 audits the charging step. Sections 4–8 give additional results, with the dependence on the inverse convention made explicit.

Use [§§3.1–3.4, pp. 573–574](https://archives.iw3c2.org/www2010/proceedings/www/p571.pdf#page=3). A permutation $`s`$ maps item $`i\in[n]`$ to its rank. Write $`a_i=w_i\bar p_i(s)`$, where $`\bar p_i(s)=(p_i-p_{s(i)})/(i-s(i))`$ for a moving item and 1 otherwise. For an item metric $`D`$, set
```math
 A_i=\sum_{j\le i} a_j D_{ij},\qquad
 B_i=\sum_{s(j)\le s(i)} a_j D_{ij},\qquad b_i=a_i(B_i-A_i).
```
In the notation of Definitions 2–3, equations (11)–(12), write
```math
 K(s)=K^*(s)=\sum_{i<j,\ s(i)>s(j)} a_i a_j D_{ij},\qquad
 R(s)=F'{}^*(s)=\sum_i |b_i|.
```
The sign is chosen for convenience. The absolute value in (12) makes it immaterial. Use (10) as directed below (12),
```math
 F(s)=F^*(s)=\tfrac12\big(R(s)+R(s^{-1})\big).
```
For the literal inverse evaluation, keep $`w,\delta,D`$ fixed and evaluate the formula at $`s^{-1}`$, including recomputation of position factors. This is the **fixed-label** reading. With **travelling data**, new label $`u`$ denotes old item $`s^{-1}(u)`$. Transport its weight and both indices of $`D`$. Positions stay with ranks. The quotient for the reverse move is unchanged since both differences change sign. Thus effective weights travel too. The two prefixes simply exchange roles at each item, so $`F=R`$. Both readings compare with forward $`K`$. Equation (11) has no inverse averaging.

We assume nonnegative effective weights. Thus moving the outer factor in (12) inside the absolute value makes no difference. The [Stanford copy](https://theory.stanford.edu/~sergei/papers/www10-metrics.pdf#page=3) uses $`p_1=1`$ and $`p_i=p_{i-1}+\delta_i`$, giving $`p_i=i`$ at unit increments.

For the proceedings constructions set $`\delta_1=2`$ and every later $`\delta_i=1`$. With the printed $`p_1=1,\ p_i=\sum_{j<i}\delta_j`$ for $`i>1`$, this gives $`p_i=i`$ and $`a_i=w_i`$. The choice $`\delta_1=2`$ is only for clean numbers. With every $`\delta_i=1`$ and the printed $`p_1=1`$, the six-item example gives $`K^*=593.04>539.68=F^*`$. Indeed $`p=(1,1,2,3,4,5)`$, so only the two endpoint factors change, both to $`4/5`$. The exact values are $`14826/25`$ and $`13492/25`$.

## 1. Six items with printed prefixes

Set all $`w_i=1`$, take $`s=(6,3,2,5,4,1)`$ in one-line notation, and use distances zero on the diagonal, 1 between distinct items of the same parity and 101 across parities. Generally, for a partition into two classes, replacing 101 by any $`q\ge1`$ gives a metric. For three distinct points the sides are either all 1 or $`1,q,q`$. Triangles with repetitions satisfy the inequality by symmetry and the zero diagonal. Separation is immediate.

The inversions of cost 101 are
```math
 (1,2),(1,4),(1,6),(2,3),(3,6),(4,5),(5,6).
```
Those of cost 1 are $`(1,3),(1,5),(2,6),(4,6)`$. Indeed the two endpoints invert with everyone, and the only remaining inversions are the two adjacent swaps. Thus $`K=7\cdot101+4=711`$.

| Item $`i`$ | $`s(i)`$ | $`A_i`$ | $`B_i`$ | $`b_i`$ |
|---:|---:|---:|---:|---:|
|1|6|0|305|305|
|2|3|101|102|1|
|3|2|102|101|−1|
|4|5|203|204|1|
|5|4|204|203|−1|
|6|1|305|0|−305|

Consequently $`R=2\cdot305+4=614`$. The permutation is the product of the disjoint transpositions $`(1\,6)(2\,3)(4\,5)`$, so both evaluations give 614. Even transporting the item data by this permutation would leave them unchanged, since it flips every parity. Hence
```math
 \boxed{K^*=711>614=F^*.}
```
This disproves the distance-only inequality for printed (8)–(10) with either inverse convention. The question also appears on [slide 33 of the authors' talk](https://theory.stanford.edu/~sergei/slides/www10-metrics.pdf#page=33). A second AI referee ran floating-point linear programs over every item metric and found no failure at unit weights with five or fewer items. That is a computation, not a proof.

## 2. Printed prefixes with either inverse

For integers $`m\ge1`$, let $`n=2m+2`$, swap $`1,n`$, and swap $`2r,2r+1`$ for $`1\le r\le m`$. Use the parity metric with $`q\ge1`$ and unit weights. Each endpoint inverts with $`m+1`$ opposite-parity items and $`m`$ same-parity items. Subtract the double-counted endpoint pair of cost $`q`$. The interior pairs retain their block order, so add exactly $`m`$ inversions of cost $`q`$. This gives
```math
 K=(3m+1)q+2m.
```
Each endpoint contributes $`(m+1)q+m`$ to $`R`$. At $`2r`$ the new prefix loses item 1 and gains $`n`$ and $`2r+1`$, a net $`1+q-q=1`$. At $`2r+1`$ it loses 1 and $`2r`$ and gains $`n`$, a net $`q-1-q=-1`$. All other memberships are unchanged. Again the permutation is its own inverse and exchanges the parity classes. Therefore
```math
 F=R=2(m+1)q+4m,\qquad K-F=(m-1)q-2m.
```
Taking $`q=m`$ and dividing numerator and denominator by $`m^2`$ shows $`K/F\to3/2`$. Any uniform upper comparison $`K\le C F`$ covering these instances requires $`C\ge3/2`$.

## 3. Cancellation in the printed prefixes

The two prefixes in (12) select items in different orders. Cancel their intersection. An inversion $`i<j,\ s(i)>s(j)`$ contributes $`c_{ij}=a_i a_jD_{ij}`$ to $`b_i`$ and $`-c_{ij}`$ to $`b_j`$. Every pair in the same order contributes zero to both differences. Thus exactly
```math
 b_i=\sum_{j>i,\ s(j)<s(i)} c_{ij}
       -\sum_{j<i,\ s(j)>s(i)} c_{ji}.\qquad\text{(A)}
```
In particular $`R\le2K`$ for nonnegative effective weights by the triangle inequality for absolute values. This conclusion concerns a single direction.

In [§4.3, pp. 575–576](https://archives.iw3c2.org/www2010/proceedings/www/p571.pdf#page=5), the type I step of Lemma 13 counts an inverted pair as an available positive footrule term. For $`(2,3)`$, $`s(3)=2\in[2,s(2)]`$. Yet
```math
 b_2=D_{23}+D_{26}-D_{21}=1,\qquad
 b_3=D_{36}-D_{31}-D_{32}=-1.
```
Neither row can pay 101. The pair occurs inside both differences, but this does not guarantee a positive summand of that size after taking magnitudes.

For the [directed slot sum](README.md#two-ways-to-count) with unit weights the six costs are $`(305,101,101,101,101,305)`$, totalling 1014. Counting all incident inversions would give $`2K`$ by (A) with the minus changed to plus. Neither calculation implements (12). Even controlling all multiplicities would leave the prefix cancellation unaccounted for. The same issue arises in applying Lemma 16 to prefixes.

The directed slot sum $`T`$ follows the worked diagram on slide 32 of the authors' talk and completes the rightward rule in §4.3 by reflection, so it may be what they intended. For unit weights [$`K\le T`$ is true](slots.md). The six-item prefix example alone is compatible with both factor-three comparisons in Theorem 17 under either inverse convention.

## 4. A sharp prefix bound for short decreasing subsequences

Let $`h`$ be the length of a longest strictly decreasing subsequence of $`s(1),\ldots,s(n)`$. For any nonnegative pair costs in (A),
```math
 2K\le (h-1)R.\qquad\text{(B)}
```
Indeed, let $`l_i`$ be the length of a longest decreasing subsequence starting at $`i`$, minus one. Each inversion $`i<j`$ has $`l_i\ge l_j+1`$ by prepending $`i`$. Equation (A) implies $`\sum_i b_i=0`$, whence
```math
 K\le \sum_{i<j,\ s(i)>s(j)} c_{ij}(l_i-l_j)
 =\sum_i l_i b_i
 \le (h-1)\sum_{b_i>0} b_i=(h-1)R/2.
```
This uses no triangle inequality for $`D`$. For $`h\le4`$, the factor $`3/2`$ is sharp for $`R`$, and for $`F`$ with travelling data or on fixed-label involutions. In Section 2 one can use both endpoints and both members of one interior pair, and at most one interior block, in a decreasing subsequence. Hence $`h=4`$ there.

## 5. A sharp factor three for fixed-label prefixes when h is at most four

Here and in Section 6 the distinction between keeping item data fixed and transporting them when inverting is essential. With fixed data, **any universal constant in $`K\le C F`$ must be at least 3**, even with $`h\le4`$, integer item weights and identity position coordinates. On this restricted class 3 suffices by (B) and $`F\ge R/2`$. The bound on $`h`$ is essential to this proof of sufficiency.

Take a core permutation $`s`$ from Section 2 on $`n`$ items. Define $`t`$ on $`2n-1`$ items by
```math
 t(i)=
 \begin{cases}
 n-1+s(i)&1\le i<n,\\
 1&i=n,\\
 i-n+1&n<i\le 2n-1.
 \end{cases}
```
Its three sets of ranks are $`n+1,\ldots,2n-1`$, the singleton 1, and $`2,\ldots,n`$, each used exactly once. The first $`n`$ items have relative order $`s`$, since $`s(n)=1`$. The last $`n`$ entries starting at index $`n`$ are increasing. A decreasing subsequence uses at most three entries before $`n`$ (the first endpoint and one interior pair), and at most one from $`n`$ onward. The core contains a decreasing subsequence of length four.

Give the first $`n`$ items weight $`W`$, a positive integer, and all others weight 1. Retain the core parity classes and put every added item in the class of item 1. This is a metric by Section 1. For fixed $`m,q`$, core-core costs scale by $`W^2`$. All other pairs have total cost bounded by $`(2n-1)^2 q W`$. Adding or deleting such inversions changes $`K`$ by at most that bound and $`R`$ by at most twice it, by (A) and $`\big||x+y|-|x|\big|\le|y|`$. Thus
```math
 K(t)/W^2\longrightarrow K(s),\qquad R(t)/W^2\longrightarrow R(s)
```
with unit core weights on the right. But $`t^{-1}(1),\ldots,t^{-1}(n)=n,n+1,\ldots,2n-1`$ in that order. There is no heavy-heavy inversion in the inverse, so $`R(t^{-1})/W^2\to0`$. Consequently
```math
 \lim_{W\to\infty}K(t)/F(t)=2K(s)/R(s).
```
A uniform $`C`$ must dominate each such limit. Now take $`q=m`$ and let $`m\to\infty`$ to obtain $`C\ge3`$. Only finite positive integer parameters are needed to exceed any given smaller constant.

## 6. Printed prefixes in the opposite direction

For printed prefixes under fixed item labels the **left** inequality of Theorem 17, $`F^*/3\le K^*`$, fails. This is the literal reading of (10), and it reproduces the paper's own example $`F^*=3K^*`$. It conflicts with the statement $`K^*(\sigma)=K^*(\sigma^{-1})`$ in the paper's §4.2. If the item data travel with the inverse, then $`F^*=F'^*\le2K^*`$ by (A), and the left inequality is true.

Here we read the proceedings example with the inferred correction below. Its displayed calculation also agrees with directed slots, so the example alone cannot identify the intended rule.

In the proceedings example following Theorem 17, read the last $`D_{bc}=0`$ as $`D_{ab}=0`$ to obtain the stated totals. This gives a pseudometric with $`D_{ac}=D_{bc}=1`$. The Stanford copy omits the example. For $`s=(n,1,\ldots,n-1)`$, $`n\ge3`$, take distance 1 to item $`n`$ and 0 among the others. With the matrix fixed, $`K_D(s)=1`$ and $`K_D(s^{-1})=n-1`$. The prefix sums (9) give 2 and $`2(n-1)`$, so the fixed-matrix (10) gives $`F_D/K_D=n`$. Replacing each off-diagonal zero by $`\varepsilon\in(0,1]`$ gives genuine metrics with ratio $`\big(n+(n-2)\varepsilon\big)/\big(1+(n-2)\varepsilon\big)`$. With traveling data the prefix average equals the forward value, which is $`2K_D`$ in this family.

For $`n=3`$ take $`s=(3,1,2)`$ with $`a,b,c`$ in that initial order. The two prefix costs are $`2(D_{ab}+D_{ac})`$ and $`2(D_{ac}+D_{bc})`$. Their average and the directed slot sum both equal $`D_{ab}+2D_{ac}+D_{bc}`$. For the whole family the two inversion stars are centred at items 1 and $`n`$, respectively. Each row in (A) has only one sign, which proves the stated prefix values including the perturbation. At zero within-class distance the directed slot sum stays 3 for all $`n\ge3`$. Only items $`1,n-1,n`$ pay anything, one each.

**A rotation with strictly positive distances.** In fact $`F/K`$ is unbounded. For $`n\ge3`$ use unit weights, the classes $`\{1\}`$ and $`\{2,\ldots,n\}`$, and $`s=(2,3,\ldots,n,1)`$. Only item $`n`$ inverts with the rest. In the inverse only item 1 inverts with the rest. Thus
```math
 K(s)=q+n-2,\quad K(s^{-1})=(n-1)q.
```
In each direction all inversions incident to any one item have the same sign in (A), so $`R=2K`$ in that direction. It follows that
```math
 \frac{F(s)}{K(s)}=1+\frac{(n-1)q}{q+n-2}.
```
This diverges for $`q=n`$. At $`n=4,q=5`$ we get $`K=7`$, $`F=22>21`$. At $`n=5,q=101`$ the values are $`K=104`$, $`K(s^{-1})=404`$, $`F=508>312`$. This also explains the issue with asserting inverse invariance of (11) for a fixed table. If instead one transports each effective weight and both indices of the distance matrix by $`s`$ for the inverse, corresponding inverted pairs have the same costs and the two endpoint signs reverse. Then $`R`$ is unchanged by (A), and the examples in Sections 5–6 do not establish those stronger conclusions for that convention.

**Scope.** No proof of a uniform upper bound for $`K/F`$ with unrestricted $`h`$ is given here. A [later page](../metric-kendall-footrule-constant/README.md) proves $`K\le2.53\,R`$, so $`K\le5.06\,F`$. The failure of a step in Lemma 13 by itself would not refute that lemma. The six-item disproof uses neither the validity of Theorem 17 nor the separate fixed-label examples.

## 7. Reduction for fixed-label prefixes

For clarity, the sharp universal constant for the fixed-data ratio $`K/F`$ is **exactly twice** the supremum $`U`$ of $`K/R`$ for unit effective weights and arbitrary item metrics, allowing infinity. In this statement we use nonnegative effective weights as intended in §3.2 and omit zero denominators. By (B), $`R=0`$ implies $`K=0`$.

First, the supremum for the single direction does not increase on allowing arbitrary nonnegative effective weights. For positive integer $`a_i`$, replace item $`i`$ by a block of $`a_i`$ unit items, retaining the internal order and permuting blocks according to $`s`$. This adapts the block construction of the source's Lemma 4. Between different blocks use the original distance. For distinct copies within a block use the minimum of the original off-diagonal distances (the one-item case has no inversions). This is a metric. Triangles spanning two blocks have two equal cross distances at least the within-block distance, and all other cases follow directly. Each inversion expands to $`a_i a_j`$ inversions. By (A) each copy of $`i`$ has signed difference $`b_i/a_i`$, so both $`K`$ and $`R`$ are preserved. For positive rational weights clear denominators, which scales both quantities by the same square. Approximate any nonnegative real vector by positive rational vectors and use continuity at each instance with positive denominator. Thus $`K/F\le 2U`$ when $`U`$ is finite.

Conversely, for any nonidentity unit instance on $`n`$ items, add $`n`$ items. Set $`t(i)=n+s(i)`$ and $`t(n+i)=i`$ for $`1\le i\le n`$. Extend the metric by using its diameter for each distinct pair involving an added item. This preserves the triangle inequalities since the original distances are bounded by that diameter. Use weights $`W`$ on the originals and 1 on added items, with identity position coordinates. Then $`t^{-1}(i)=n+i`$ on the original items, so the inverse has no heavy-heavy inversion. Exactly as in Section 5, total incident costs of pairs involving added items are at most $`4n^2 W`$ times the diameter in either direction. Dividing by $`W^2`$ and taking the limit gives $`K(t)/F(t)\to 2K(s)/R(s)`$. Taking suprema proves the assertion, also when $`U`$ is infinite.

Hence the right side of Theorem 17 for unrestricted size and fixed item data, on this nonnegative domain, is equivalent to $`U\le3/2`$. The reduction alone gives no such inequality. With travelling data the supremum for printed $`K/F`$ is just $`U`$, by the first half of the argument. Allowing zero distances between distinct items would give the same suprema. Add a positive multiple of the discrete metric and use continuity at positive denominators.

## 8. Certificates for unit-weight prefixes through seven items

With unit effective weights, for $`n\le7`$ and $`h\ge5`$ we verify $`8K\le9R`$. This is a finite calculation on permutations with a symbolic inequality covering **all** item metrics. Together with (B) it proves $`K\le3R/2`$ for all $`n\le7`$ at unit weights. It gives no general minimality result for $`K>F`$.

Here is the certificate argument. Use zero-based items and ranks in the data. For each permutation word containing a decreasing five, [the data](checks/bounds.json) contain potentials $`0\le y_i\le9/4`$ and a list of tuples $`(a,b,c,v)`$ with $`v\ge0`$. Each tuple uses three distinct items forming a decreasing triple in index order. The checker expands
```math
 \sum_i y_i b_i - K - \sum_{(a,b,c,v)}v(D_{ac}+D_{bc}-D_{ab})
```
and checks that every coefficient of every unordered pair variable is nonnegative. Diagonal entries vanish. Thus for a metric the subtracted terms are nonnegative and $`K\le\sum_i y_i b_i\le(9/4)R/2`$, using (A). This certificate even works for arbitrary nonnegative symmetric costs satisfying triangle inequalities only within decreasing triples.

The [standalone verifier](checks/check_bounds.py) enumerates permutations by successive choice of letters and tests all five-position subsets for strict decrease. It requires the exact set of 485 keys, checks the potentials and tuples and recomputes coefficients from prefix membership. The [search](checks/find_bounds.py) uses a longest-subsequence recurrence and a rational simplex tableau on inversion costs. The correctness of simplex and any claim of optimality are unnecessary. These finite certificates are separate from the Lean proof of the counterexample.
