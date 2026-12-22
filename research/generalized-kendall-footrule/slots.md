# The directed slot sum is at least the Kendall cost

> **Checking status** — written by an AI referee and checked by two more AI sessions. The first referee found the lower bound and the example above factor three. The second referee checked the argument and wrote the detailed proof below. The AI session building this page also checked the proof line by line and [independently verified both bounds](checks/routes.py) through seven items. See the [upper bound](upper.md) for the separate review status of factor four.

Let $`s`$ be a permutation of $`\{1,\ldots,n\}`$ and $`D_{ij}=d(i,j)`$ a pseudometric on the items. Distances are symmetric and nonnegative, vanish on the diagonal and satisfy the triangle inequality. Distinct items may have distance zero. All weights are one.

Use $`s(i)`$ for item $`i`$'s final rank and $`o=s^{-1}`$. Write $`K_D(s)=\sum_{i<j,\ s(i)>s(j)}D_{ij}`$. Define the directed slot sum $`T_D(s)=\sum_i\sum_{x\in I_i}D_{i,o(x)}`$, where $`I_i=[i,s(i))`$ for rightward moves, $`I_i=(s(i),i]`$ for leftward moves, and $`I_i=\varnothing`$ for fixed points. This follows the worked diagram on slide 32 and completes the rightward rule in §4.3 by reflection. On that slide $`s=(2,3,1,4)`$ and item 2 pays $`D_{21}`$. The slide's displayed formula and equation (9) instead give $`D_{23}`$ for it. Equation (10) averages two prefix costs. Theorem 1 concerns the unit-weight inequality $`K_D\le T_D`$.

Slots are integers. Below we omit the subscript $`D`$. See [slide 32](https://theory.stanford.edu/~sergei/slides/www10-metrics.pdf#page=32), [§4.3](https://archives.iw3c2.org/www2010/proceedings/www/p571.pdf#page=6) and [the two formulas](README.md#two-ways-to-count).

**Theorem 1 (directed slots, unit weights).** $`K\le T`$. For a metric with positive off-diagonal entries the inequality is strict unless $`s`$ is the identity. The constant 1 is sharp for every size from three on. On two items $`T=2K`$.

## 1. Account for each unordered pair

Write $`[E]`$ for the indicator of $`E`$. The coefficient of $`d(i,j)`$ in $`T`$ is
$`[s(j)\in I_i]+[s(i)\in I_j]`$. We compute coefficients in $`K-T`$ before substituting any distances. Call a mover rightward if $`s(i)>i`$ and leftward if $`s(i)<i`$.

* A fixed item makes no payment. Another item pays for it exactly when it passes its rank, precisely the inversion condition. Two fixed items contribute nothing.
* For two rightward items $`i<j`$, if $`s(i)>s(j)`$ then $`i`$ pays for $`j`$ once and $`j`$ does not pay for $`i`$. If $`s(i)<s(j)`$, only $`j`$ can pay, and it does so exactly for $`j\le s(i)<s(j)`$. Call this a right crossing. It has coefficient $`-1`$.
* For two leftward items $`i<j`$, if $`s(i)>s(j)`$ then $`j`$ pays for $`i`$ once and $`i`$ does not pay for $`j`$. If $`s(i)<s(j)`$, only $`i`$ can pay, exactly for $`s(i)<s(j)\le i`$. Call this a left crossing. It too has coefficient $`-1`$.
* Take a rightward $`r`$ and a leftward $`\ell`$. If $`\ell<r`$, or if $`r<\ell`$ and $`s(r)<s(\ell)`$, there is neither inversion nor payment. Otherwise $`r<\ell`$ and $`s(\ell)<s(r)`$. The payment by $`r`$ has indicator $`[r\le s(\ell)]`$ and the one by $`\ell`$ has indicator $`[s(r)\le\ell]`$.

The following table gives the coefficient in $`K-T`$ in the inverted mixed case.

| | $`s(r)\le\ell`$ | $`\ell<s(r)`$ |
|---|---:|---:|
| $`s(\ell)<r`$ | $`0`$ | $`+1`$ |
| $`r\le s(\ell)`$ | $`-1`$ | $`0`$ |

The coefficient of $`d(r,\ell)`$ in $`K-T`$ is $`[r<\ell<s(r)]-[r\le s(\ell)<s(r)]`$. This is a statement about multiplicities even if $`d(r,\ell)=0`$. Call this identity (1). In noninverted mixed cases both indicators vanish.

In particular an exchange of endpoints, $`s(\ell)=r`$ and $`s(r)=\ell`$, gives two payments and one inversion. Equality with the home rank counts in each direction. Two final ranks never tie.

## 2. Assign the coefficients to slots

In this argument $`R`$ is a list of rightward items. Just before slot $`x`$, form
```math
R=(i\mid i<x\le s(i))\ \text{in increasing order of }i,
\qquad
L=(\ell\mid s(\ell)<x\le\ell)\ \text{in increasing order of }s(\ell).
```
These are the items going in opposite directions across the cut after $`x-1`$. Their lengths agree. Each equals $`x-1`$ minus the number of items with both initial and final rank below $`x`$. Write $`m`$ for that length. The lists after $`x`$ are the lists before $`x+1`$.

Let $`p=x`$ and $`q=o(x)`$. If either item is fixed then $`p=q`$, so the lists are unchanged and the charge is zero. Otherwise a rightward $`p`$ joins the end of $`R`$, or a leftward $`p`$ leaves $`L`$. A leftward $`q`$ joins the end of $`L`$, or a rightward $`q`$ leaves $`R`$.

Allocate the two terms of (1) and the two kinds of crossings separately.

* Give the positive term to $`x=\ell`$. Its partners are the rightward items in the **old** $`R`$ except an item ending at $`x`$. The strict inequality $`\ell<s(r)`$ excludes that item.
* Give the negative term to $`x=s(\ell)`$. Its partners are exactly the **new** $`R`$, including an item starting at $`x`$.
* Give a right crossing $`i<j`$ to $`x=s(i)`$. Then $`i=q`$ leaves $`R`$. Its partners are all entries after it in the old list, plus $`p`$ if $`p`$ joins. The latter is the tie $`j=s(i)`$.
* Give a left crossing $`i<j`$ to $`x=i`$. Then $`i=p`$ leaves $`L`$. Its partners are all entries after it in the old list, plus $`q`$ if $`q`$ joins. The latter is the tie $`s(j)=i`$.

Put $`d(u,S)=\sum_{v\in S}d(u,v)`$. For lists of lengths $`u,v`$ define $`\Psi=\sum_{1\le a\le u,\ 1\le b\le v,\ a<b}d(r_a,\ell_b)`$. In D, deletion of $`q`$ first leaves $`u=m-1`$, $`v=m`$. In B, the bound $`d(r_a,\ell_a)-d(q,\ell_a)\le d(r_a,q)`$ is applied separately for each $`a>k`$ before summing.

Let $`S_{>u}`$ mean the part of the old list strictly after entry $`u`$. Write $`R'`$ for $`R`$ with $`q`$ deleted when $`q`$ is rightward. With $`+`$ on lists denoting append, the rules give the following charge $`c_x`$.

| Case | $`p,q`$ | New $`R`$ | New $`L`$ | $`c_x`$ |
|---|---|---|---|---|
| A | right, left | $`R+p`$ | $`L+q`$ | $`-d(q,R)-d(p,q)`$ |
| B | right, right | $`R'+p`$ | $`L`$ | $`-d(q,R_{>q})-d(p,q)`$ |
| C | left, left | $`R`$ | $`(L\setminus\{p\})+q`$ | $`d(p,R)-d(q,R)-d(p,L_{>p})-d(p,q)`$ |
| D | left, right | $`R'`$ | $`L\setminus\{p\}`$ | $`d(p,R')-d(q,R_{>q})-d(p,L_{>p})`$ |

Each signed term was assigned once. Even when the two indicators in (1) cancel, they may be assigned at different slots. Thus $`\sum_x c_x=K-T`$.

## 3. Pay for each slot with a potential

For clarity, the potential on two ordered lists of possibly unequal lengths is
```math
\Psi(U,V)=\sum_{\substack{1\le a\le |U|,\ 1\le b\le |V|\\ a<b}} d(u_a,v_b).
```
Write $`R=(r_1,\ldots,r_m)`$ and $`L=(\ell_1,\ldots,\ell_m)`$. We show $`c_x+\Delta\Psi\le0`$, where the change is new minus old. The fixed case gives equality. For compactness set
```math
H(u,v;w)=d(u,v)-d(u,w)-d(w,v)\le0.
```
Every use of the triangle inequality below is one such term.

**A.** Appending $`q`$ to $`L`$ adds a column of cost $`d(q,R)`$. The new last row for $`p`$ contributes zero. The remainder is $`-d(p,q)\le0`$.

**B.** Let $`q=r_k`$. Deleting row $`k`$ loses $`d(q,\ell_a)`$ for each $`a>k`$. Each old row $`a>k`$ now has index $`a-1`$, so gains precisely $`d(r_a,\ell_a)`$. Appending $`p`$ contributes zero. Therefore
```math
c_x+\Delta\Psi=-d(p,q)+\sum_{a=k+1}^m H(r_a,\ell_a;q)\le0.\qquad\text{(2)}
```

**C.** Let $`p=\ell_k`$. Deleting column $`k`$ loses $`d(r_a,p)`$ for $`a<k`$. Each old column $`b>k`$ now has index $`b-1`$ and loses just $`d(r_{b-1},\ell_b)`$. The new column for $`q`$ adds $`d(r_a,q)`$ for $`a<m`$. Combining with the charge leaves
```math
\begin{aligned}
c_x+\Delta\Psi
&=\sum_{a=k}^m d(p,r_a)-d(q,r_m)-d(p,q)
 -\sum_{b=k+1}^m\big(d(r_{b-1},\ell_b)+d(p,\ell_b)\big)\\
&=\sum_{b=k+1}^m H(p,r_{b-1};\ell_b)+H(p,r_m;q)\le0 .
\end{aligned}
```
Here $`m\ge1`$ because $`p`$ is present. The last triangle is needed even when $`k=m`$.

**D.** Let $`q=r_h`$ and $`p=\ell_k`$. Delete $`q`$ first, keeping all $`m`$ columns. The row calculation in B (with row index now called $`h`$) is unchanged because the appended row there cost zero. With $`-d(q,R_{>q})`$ this gives the sum in (2) without its $`-d(p,q)`$.

Now $`R'=(r'_1,\ldots,r'_{m-1})`$. Deleting $`p`$ loses the terms with $`a<k`$ in its column and the term in row $`b-1`$ of each later column $`b`$. Against $`d(p,R')-d(p,L_{>p})`$ the remainder is
```math
\sum_{a=k}^{m-1}d(p,r'_a)-
\sum_{b=k+1}^m\big(d(r'_{b-1},\ell_b)+d(p,\ell_b)\big)
=\sum_{b=k+1}^m H(p,r'_{b-1};\ell_b)\le0 .
```
The calculation allows $`h<k`$, $`h=k`$ and $`h>k`$. Deletion of the row never renumbers a column. Empty ranges contribute zero, including both sums of triangles in D when $`m=1`$.

Both lists are empty before slot 1 and after slot $`n`$. The potential changes telescope, giving $`K-T=\sum_x(c_x+\Delta\Psi)\le0`$. If $`s`$ is nonidentity, the first nonfixed slot has empty old lists and must be A. Its remainder is strictly negative when distinct items have positive distance.

## 4. Sharpness and the role of distances

For $`s=(3,2,1)`$, set $`d(1,2)=d(2,3)=1`$ and $`d(1,3)=\varepsilon`$. For $`0<\varepsilon\le2`$ this is a metric and
```math
\frac KT=\frac{2+\varepsilon}{2+2\varepsilon}\longrightarrow 1
\quad(\varepsilon\downarrow0).
```
At zero it is a pseudometric with $`K=T=2`$. No division by a distance or identification of zero-distance items was needed. In particular $`T=0`$ forces $`K=0`$.

Without triangles the inequality can fail. For $`s=(2,4,1,3)`$ set $`d(2,3)=5`$ and every other off-diagonal distance to 1, symmetrically. The inversions are $`(1,3),(2,3),(2,4)`$, so $`K=7`$. All six slot payments cost 1, so $`T=6`$.

Appending fixed points preserves both costs. To extend a nonzero metric or pseudometric, take the old diameter as the distance for every distinct pair involving a new item. This preserves triangles. For one item both costs vanish.

## 5. Directed slots can cost more than three times Kendall

**Theorem 2 (directed slots, unit weights).** Even for a metric, $`T>3K`$ is possible.

Take $`s=(3,1,4,2)`$, so $`o=(2,4,1,3)`$. For distinct items use distance 1 within $`\{1,2\}`$ and $`\{3,4\}`$, and $`q`$ across. At $`q=5`$ each nontrivial triangle has sides $`1,5,5`$. More generally the construction is a metric for $`q\ge1/2`$. The inversion list is $`(1,2),(1,4),(3,4)`$, hence $`K=1+q+1`$.

| Payer | Slots in travel order | Final occupants | Cost at $`q=5`$ |
|---|---|---|---:|
| 1 | 1, 2 | 2, 4 | $`1+5=6`$ |
| 2 | 2 | 4 | $`5`$ |
| 3 | 3 | 1 | $`5`$ |
| 4 | 4, 3 | 3, 1 | $`1+5=6`$ |

Thus $`T=4q+2`$ and $`T-3K=q-4`$. At 5 this is **$`22-21=1`$**. As $`q`$ grows, $`T/K`$ tends to 4. Equivalently, scale by $`1/q`$ and let the within-block distances fall to zero. The [matching proof](upper.md) shows that four is best possible.

**Why the factor-three argument does not transfer to directed slots.** In [§4.3](https://archives.iw3c2.org/www2010/proceedings/www/p571.pdf#page=6) write $`P_i,Q_i`$ for the lists before Definition 14.

Lemma 16 counts at most one direct payment per inversion. With directed slots both endpoints can pay. In $`(3,1,4,2)`$ the inversion $`(1,4)`$ is paid directly by 1 and 4, and is used again in routing $`D_{31}`$ via 4 and $`D_{24}`$ via 1. The paper's classification explicitly treats only rightward payers. Even there its equal-index map can violate Definition 14(b). For $`s=(3,4,5,1,2)`$ the ordered lists are $`P_2=(1)`$, $`P_3=(1,2)`$ and $`Q_2=Q_3=(4,5)`$. Thus $`\nu_2(1)=\nu_3(1)=4`$.

Indeed $`P_i`$ orders $`j<i\le s(j)<s(i)`$ by increasing $`s(j)`$, and $`Q_i`$ orders $`s(k)\le i<k`$ by increasing $`k`$. The collision uses the printed rules in both copies.

## 6. Averaging directed slots and changing the weights

Equation (10) averages printed prefixes. For comparison, try the same operation on directed slots.

**Travelling data.** Put $`D^s_{uv}=D_{o(u),o(v)}`$. Applying Theorem 1 to $`(s,D)`$ and $`(s^{-1},D^s)`$ and matching inverted pairs yields $`K_D(s)\le\big(T_D(s)+T_{D^s}(s^{-1})\big)/2`$. By the upper bound for directed slots in each direction, this average is also at most $`4K`$. The five-item example below rules out $`3K`$.

**Fixed labels.** Both inequalities with constants 1 and 3 can fail. For the four-item example above the values are

| Evaluation | $`K`$ | Slots $`T`$ | Prefixes $`R`$ |
|---|---:|---|---|
| Forward | 7 | $`(6,5,5,6)`$ | $`(6,1,1,6)`$ |
| Inverse, fixed matrix | 15 | $`(5,6,6,5)`$ | $`(5,10,10,5)`$ |
| Inverse, traveling matrix | 7 | $`(1,6,6,1)`$ | $`(1,6,6,1)`$ |

Both fixed-matrix averages are 22, including $`(14+30)/2`$ for (10). With traveling data they are 18 for slots and 14 for prefixes. The four-item example therefore does not witness failure for those last two.

For the next examples distances are 1 within blocks between distinct items.

* For $`(2,4,5,1,3)`$ with blocks $`\{1,3,4\},\{2,5\}`$ and cross cost 21, the inversion costs sum to $`1+21+1+1+21=45`$. Forward slots give $`(1,22,42,43,22)`$ and traveling inverse slots give $`(23,21,42,42,22)`$. The average $`(130+150)/2=140>135`$ checks.
* For $`(2,4,1,5,3)`$ with blocks $`\{1,2,4\},\{3,5\}`$ and cross cost 20, the four inversions all cost 20. Forward slots give $`(20,21,21,1,40)`$ and fixed-matrix inverse slots give $`(2,1,21,21,1)`$. Their average $`149/2<80`$ checks.

**Product weights on directed slots.** Keep one slot per item and replace each distance by $`w_iw_jD_{ij}`$ in both sums. Take $`s=(2,4,1,3)`$, all off-diagonal $`D_{ij}=1`$ and weights $`(1,W,W,1)`$. The inversions cost $`W,W^2,W`$ and the slot costs by item are $`W,2W,2W,W`$. For the weighted example, $`K=W^2+2W`$ and $`T=6W`$, so take $`W>4`$. The pair costs $`w_iw_jD_{ij}`$ need not satisfy triangles, and each item occupies one slot in this variant. Hence this weighted variant admits no uniform bound on $`K/T`$.

For the separate family extending the proceedings example see [printed prefixes, §6](proof.md#6-printed-prefixes-in-the-opposite-direction). There the directed slot cost is 3 at zero within-class distance for every $`n\ge3`$.
