# E-optimality of a central common treatment for saturated block designs

## Theorem

Let $`b,k\ge2`$ and $`v=b(k-1)+1`$. In the fixed-effects model
```math
\mathbb E Y_{pi}=\mu+\beta_p+\tau_{D(p,i)},\qquad
\mathrm{Cov}(Y)=\sigma^2 I_b\otimes R,
\qquad R_{ij}=\rho_{|i-j|},
```
assume $`\sigma^2>0`$, $`R`$ is positive definite and
$`1=\rho_0>\rho_1\ge\cdots\ge\rho_{k-1}\ge0`$.
Among all connected designs, a design with one common treatment in a central position in every block and every other treatment occurring once is E-optimal. For even $`k`$, either middle position can be used independently in each block.

This proves the conjecture of [B. Jin and J. P. Morgan, §6](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/library/preprints/saturatedblockdesigns.pdf) ([journal article](https://doi.org/10.1016/j.jspi.2006.06.048)). In fact the variance bound comparison uses only positive semidefiniteness and nonincreasing Toeplitz entries. Normalize variances by $`\sigma^2`$ and **number plots from $`0`$ to $`k-1`$** throughout. The left centre $`c=\lfloor(k-1)/2\rfloor`$ is their plot $`\lfloor(k+1)/2\rfloor`$ in one-based indexing.

## 1. Reduction for all block counts

Define $`Q(z)=z^\top Rz`$. For each block $`p`$, let $`x_p`$ be the weights of a linear estimator. Block effects force $`\sum_i x_{pi}=0`$. Such weights estimate the contrast with coefficients
```math
m_a=\sum_{p,i:\,D(p,i)=a} x_{pi}.
```
Indeed these coefficients sum to zero and the intercept cancels as well. Connectedness says that this map onto the treatment contrast space is surjective. Both spaces have dimension $`b(k-1)=v-1`$, so the weights are unique and in particular are best linear unbiased (Jin and Morgan, Lemma 2.1). Therefore the E-value to minimize is
```math
E(D)=\max_{x\ne0,\ \sum_i x_{pi}=0\ \forall p}
\frac{\sum_p Q(x_p)}{\sum_a m_a^2}.
\qquad\text{(1)}
```
The numerator uses the zero cross-block covariances. To see the eigenvalue interpretation explicitly, fix an orthonormal basis of the treatment contrast space and let $`V`$ be the covariance of the estimators of these basis contrasts in the chosen variance units. The inverse weights map is linear. Thus for a contrast with basis coordinates $`u`$, the numerator of (1) is $`u^\top V u`$ and the denominator is $`u^\top u`$. The maximum exists on the unit sphere and equals the largest eigenvalue of $`V`$ by the spectral theorem. It is the reciprocal of the least nonzero eigenvalue of the information matrix, so this is the usual E-criterion.

The bipartite incidence multigraph with blocks and treatments as vertices and observations as edges is connected. Otherwise the treatment coefficients would sum to zero separately on each component, preventing estimation of a difference between components. There are $`bk=b+v-1`$ edges, so the graph is a tree. In particular, plots in a block have distinct treatments, two blocks have at most one treatment in common, and some pair shares a treatment.

For a plot $`s`$ put
```math
F_s(z)=\sum_{i\ne s} z_i^2,\qquad
L_s=\max_{\mathbf 1^\top z=0,\ z\ne0}\frac{Q(z)}{F_s(z)}.
```
The entries off $`s`$ are free and $`z_s=-\sum_{i\ne s}z_i`$. Consequently $`F_s`$ is positive on nonzero balanced vectors, and $`L_s`$ is the top eigenvalue of the difference covariance
```math
\Gamma_s(i,j)=R_{ij}-R_{is}-R_{sj}+R_{ss},\qquad i,j\ne s.
\qquad\text{(2)}
```

The next step sharpens Jin and Morgan's method of two linked blocks (their Lemma 5.3 and Theorem 5.4) by allowing a different worst vector in each block.
For blocks sharing a treatment in plots $`s,t`$, choose maximizers $`z,w`$ with $`F_s(z)=F_t(w)=1`$. Choose $`(\alpha,\beta)\ne(0,0)`$ satisfying $`\alpha z_s+\beta w_t=0`$. Use $`\alpha z,\beta w`$ in these two blocks and zero elsewhere. The shared label cancels and the active free positions have distinct labels. Even if a label occurs in other blocks, those blocks carry zero weights. Thus
```math
E(D)\ \ge\ \frac{\alpha^2 L_s+\beta^2 L_t}{\alpha^2+\beta^2}
\ \ge\ \min_j L_j .
\qquad\text{(3)}
```
For a star with common treatment at plots $`s_p`$, differences from it estimate all contrasts and
```math
\|m\|^2=\sum_p F_{s_p}(x_p)+\left(\sum_p x_{p,s_p}\right)^2.
```
Choosing all $`s_p`$ among minimizers gives $`E(D)\le\min_j L_j`$. Moreover a uniform choice $`s_p=s`$ gives exactly $`L_s`$ by (3). This proves $`\min_D E(D)=\min_s L_s`$. Already for $`b=2`$ the central assertion is equivalent to
```math
L_c\le L_s\quad(0\le s<k).
\qquad\text{(4)}
```
The same inequality suffices for every $`b`$. Reversing a vector preserves $`Q`$ and balance and reverses the anchor in $`F`$, so $`L_s=L_{k-1-s}`$.

## 2. Making the right side nonnegative

The new step is a change of the free coefficients at $`c`$. It achieves
```math
\sum_i w_i=0,\quad F_c(w)=F_c(z),\quad Q(w)\ge Q(z),
\qquad w_c\le0,\quad w_j\ge0\quad(j>c)
\qquad\text{(5)}
```
for every balanced $`z`$. No sign is imposed on the left side.

Write $`d(a)=\rho_0-\rho_a`$. The two entries of (2) for distances $`a,b`$ on the same and opposite sides, respectively, are
```math
A_{ab}=d(a)+d(b)-d(|a-b|),\qquad
B_{ab}=d(a)+d(b)-d(a+b).
```
Only use $`B_{ab}`$ when $`a+b<k`$. Although $`B_{ab}`$ may be negative, **both $`A_{ab}+B_{ab}`$ and $`A_{ab}-B_{ab}`$ are nonnegative** whenever both are defined. Indeed
```math
A_{ab}-B_{ab}=\rho_{|a-b|}-\rho_{a+b}\ge0.
```
For the sum take the vector $`h=e_0-e_a-e_b+e_{a+b}`$ in one block. Direct expansion gives
```math
0\le Q(h)=4\rho_0-4\rho_a-4\rho_b+2\rho_{|a-b|}+2\rho_{a+b}
=2(A_{ab}+B_{ab}).
\qquad\text{(6)}
```
This includes $`a=b`$, with coefficient $`-2`$ at the repeated index.

For $`1\le a\le c`$ set
```math
p_a=(z_{c+a}+z_{c-a})/2,\qquad q_a=(z_{c+a}-z_{c-a})/2 .
```
For even $`k`$ there is also a single extra plot on the right at distance $`r=c+1`$, with coefficient $`t=z_{c+r}`$. Omit all $`t`$-terms for odd $`k`$. By (2),
```math
\begin{aligned}
Q(z)={}&2\sum_{a,b=1}^{c}
\big[(A_{ab}+B_{ab})p_ap_b+(A_{ab}-B_{ab})q_aq_b\big]\\
&+2t\sum_{a=1}^c\big[(A_{ar}+B_{ar})p_a+(A_{ar}-B_{ar})q_a\big]
+2d(r)t^2 .
\end{aligned}
\qquad\text{(7)}
```
For two pairs the parallel products sum to $`2(p_ap_b+q_aq_b)`$ and the crossed products to $`2(p_ap_b-q_aq_b)`$, giving the first line. The extra plot sees $`p_a+q_a`$ on its own side and $`p_a-q_a`$ across the anchor. All sums of distances needed in (7) are at most $`k-1`$, including $`a+r`$. The extra plot's diagonal only uses $`r`$.

Replace $`p,q,t`$ by their componentwise absolute values and reset the anchor to balance. Each term in (7) weakly increases by (6) and monotonicity. The free squared norm $`2\sum_a(p_a^2+q_a^2)+t^2`$ stays fixed. On the right we now have $`|p_a|+|q_a|`$ and possibly $`|t|`$. The sum of all free entries is $`2\sum_a|p_a|+|t|`$, with the same omission convention. This proves (5).

## 3. Moving to any other anchor

It suffices by reversal to take $`0\le s\le c`$. Starting with $`w`$ from (5), reflect the prefix $`0,\ldots,M`$, $`M=s+c\le2c\le k-1`$. In each pair $`i<i'=M-i`$ put the smaller entry on the left and the larger on the right. Keep the possible midpoint and the remaining suffix fixed. Call the result $`y`$. Balance and the full squared norm are preserved. In particular, for $`s<c`$,
```math
y_s=\min(w_s,w_c)\le w_c\le0,
\qquad F_s(y)\le F_c(w).
\qquad\text{(8)}
```
For $`s=c`$ the midpoint $`c`$ stays fixed. The inequality in (8) is useful precisely because a left coefficient may be more negative than the anchor.

We verify $`Q(y)\ge Q(w)`$ by reflected sorting, as in our [earlier AR(1) proof, §3](../saturated-blocks-ar1-correlation/proof.md), which numbers plots from 1. The full argument is repeated here.

* The diagonal sum, within-pair products, interactions of a pair with a fixed midpoint, and interactions between unchanged entries are invariant.
* For two pairs with left indices $`i,j`$ and entries $`(x,x'),(u,u')`$, one order of their interaction is
  ```math
  B(x+x')(u+u')+(A-B)(xu+x'u'),\qquad
  A=\rho_{|i-j|},\quad B=\rho_{M-i-j}.
  ```
  Since $`2\max(i,j)\le M`$, $`A\ge B`$. Sorting increases $`xu+x'u'`$ by $`|x-x'||u-u'|`$ if the pairs had opposite order and leaves it unchanged otherwise.
* For $`j>M`$, $`w_j\ge0`$ by (5) since $`M\ge c`$. If $`x>x'`$ in a pair, swapping gives the gain $`w_j(x-x')(\rho_{j-i'}-\rho_{j-i})\ge0`$ in one order of this interaction.

Both orders give the same change. Thus for every balanced nonzero $`z`$ there is a balanced nonzero $`y`$ with $`Q(y)\ge Q(z)\ge0`$ and $`0<F_s(y)\le F_c(z)`$. Taking the maximum proves (4). Section 1 now gives the theorem, including independent choices of either centre when $`k`$ is even. $`\square`$

## 4. Which uniform stars are closest?

The proof gives the stronger ordering
```math
L_0\ge L_1\ge\cdots\ge L_c.
\qquad\text{(9)}
```
Thus, for $`k\ge3`$, among stars using one fixed noncentral position throughout, a nearest noncentral position is best. The positions reflected across the middle have the same value. This statement allows ties.

To see (9), start at any $`u\le c`$ and pair plots about $`u`$. The extra right-hand distances now form the set $`T=\{u+1,\ldots,k-1-u\}`$. In (7) replace $`c`$ by $`u`$, sum its mixed term over $`r\in T`$ with coefficients $`t_r`$, and replace the last term by
```math
\sum_{r,l\in T} A_{rl}t_rt_l.
```
These coefficients are nonnegative because $`d`$ is nondecreasing, $`d(0)=0`$ and $`|r-l|\le\max(r,l)`$. In the mixed terms $`a+r\le u+(k-1-u)=k-1`$, so (6) still applies. Hence (5) holds with $`u`$ in place of $`c`$, and §3 applies to every $`s\le u`$.

**Strict version for uniform stars.** If $`R`$ is positive definite and $`\rho_0>\rho_1>\cdots>\rho_{k-1}`$, all inequalities in (9) are strict. Fix $`s<u\le c`$ and start with a maximizing vector for $`L_u`$. After the absolute values in §2 the vector $`w`$ still maximizes, with nonnegative $`p,q,t`$ in the coordinates about $`u`$.

For positive distances the coefficients $`A+B`$ are strictly positive by (6), since $`h\ne0`$, and $`A-B>0`$ by strict decrease. The coefficients $`A_{rl}`$ are also strictly positive. Whenever a zero coordinate in (7) or its extension has a strictly positive coupling to a positive coordinate, increasing the zero coordinate by $`\epsilon>0`$ adds a positive linear term to $`Q`$ and only a quadratic term to $`F_u`$, contradicting maximality for sufficiently small $`\epsilon`$. Thus within the $`p`$ group and within the $`q`$ group, one positive coordinate forces all in that group positive. Each extra coordinate is coupled to both groups. Since $`u\ge1`$ and the vector is nonzero, all right entries of $`w`$ are strictly positive. Also if $`w_u=0`$, balance forces $`p=t=0`$, so all $`q_a>0`$ and $`w_s<0`$.

If $`w_s<w_u`$, sorting gives strict decrease in (8), and $`Q(w)>0`$. If $`w_s>w_u`$, swapping this pair gives strict gain against plot $`k-1`$ in the unmatched suffix, since $`s+u<k-1`$. Either way $`L_s>L_u`$. In the remaining case $`w_s=w_u`$, suppose $`L_s=L_u=L`$. Then $`F_s(w)=F_u(w)`$, so $`w`$ maximizes both quotients. The two functions $`Q-LF_s`$ and $`Q-LF_u`$ both attain their balanced-space maximum zero there. Their difference $`L(z_s^2-z_u^2)`$ must have zero derivative at $`w`$ along $`e_s-e_u`$. Thus $`2L(w_s+w_u)=0`$, forcing both entries zero, which was ruled out above. This proves strictness. It concerns the single-position values only.


## Scope and attribution

Jin and Morgan supply the model, the design, the structure of saturated designs, the value at the centre and the method of two linked blocks. The exact minimax formula and the sorting step come from our [earlier page on AR(1) correlation](../saturated-blocks-ar1-correlation/README.md). New here are the sum and difference coordinates, the use of the four-plot variance (6), and the weaker conditions in (5) and (8). Together they remove that page's assumption that $`1-\rho`$ is subadditive. We compared the statement with the 2006 preprint, not with the 2008 journal text.
