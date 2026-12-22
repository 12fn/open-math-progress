# A common central treatment is E-optimal for saturated blocks with nonnegative AR(1) correlation

## Statement

Use the fixed-effects model (1) of [Bo Jin and J. P. Morgan, *Optimal Saturated Block Designs when Observations are Correlated*](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/library/preprints/saturatedblockdesigns.pdf) (preprint, 15 June 2006). In §6 they write “We conjecture that the same strategy is E-optimal” and for AR(1) report “we have done no better than proving optimality of d∗ for k ≤ 4.” The strategy is their design (6). We prove the AR(1) assertion and a sufficient condition for the wider conjecture.

There are $`b\ge2`$ blocks of size $`k\ge2`$, with $`v=b(k-1)+1`$ treatments. Observations have means
```math
\mathbb E Y_{pi}=\mu+\beta_p+\tau_{D(p,i)}.
```
The covariance is $`\sigma^2 I_b\otimes R`$, with $`\sigma^2>0`$ and $`R`$ positive definite. Divide variances by $`\sigma^2`$ throughout. The comparison class consists of **all connected layouts** with these parameters. Write $`E(D)`$ for the largest variance of a best linear unbiased estimator of a treatment contrast with Euclidean coefficient norm one. This is the quantity minimized in §5, equivalently the largest eigenvalue of the Moore–Penrose inverse of the adjusted treatment information matrix in unit variance scale.

Call a design a *star* if one treatment occurs once in every block and all remaining treatments occur once overall. Positions are numbered from 1. The centres are $`\lfloor(k+1)/2\rfloor`$ and $`\lceil(k+1)/2\rceil`$, coincident for odd $`k`$.

**Theorem.** For $`R_{ij}=r^{|i-j|}`$, $`0\le r<1`$, a star with the repeated treatment at a centre in every block minimizes $`E(D)`$. Either centre can be chosen independently in each even block. For $`0<r<1`$ these are all minimizers. For $`r=0`$ all stars and only stars minimize, regardless of position.

**Extension.** Suppose $`R_{ij}=\rho_{|i-j|}`$ satisfies (3)–(5) of Jin and Morgan, so $`1=\rho_0>\rho_1\ge\cdots\ge\rho_{k-1}\ge0`$. The central stars minimize whenever $`d(h)=1-\rho_h`$ satisfies
```math
d(a+b)\le d(a)+d(b)\quad(a,b\ge0,\ a+b<k).
\qquad\text{(1)}
```
We also give the equality rule in this class. The centre assertion for the full family (3)–(5) is proved on a [later page](../saturated-blocks-central-treatment/proof.md).

## 1. Why the saturated design permits a lower bound

Write $`x_p\in\mathbb R^k`$ for linear estimator weights in block $`p`$. They estimate a treatment contrast unbiasedly precisely when $`\sum_i x_{pi}=0`$ in each block, with contrast coefficients
```math
m_a=\sum_{p,i:\ D(p,i)=a} x_{pi}.
```
Indeed the block sums remove the nuisance effects and summing the coefficients over treatments gives zero. The map $`x\mapsto m`$ on these weights is onto the contrast space by connectedness. Its domain and codomain have the same dimension $`b(k-1)=v-1`$. Hence it is bijective. **Every such estimator is the unique linear unbiased estimator of its contrast**, even if treatments it uses occur in other blocks. Thus
```math
E(D)=\max_{x\ne0,\ \sum_i x_{pi}=0\ (\forall p)}
\frac{\sum_p Q(x_p)}{\sum_a m_a^2},\qquad Q(z)=z^T Rz .
\qquad\text{(2)}
```
The numerator uses zero cross-block covariances. The maximum exists by compactness on the unit sphere in the contrast space and invertibility. Without injectivity a high variance of a particular estimator would not give this lower bound.

The bipartite incidence multigraph has block and treatment vertices, with one edge per observation. It is connected, since otherwise treatment coefficients in each component would have to sum separately to zero, contrary to estimability. It has $`bk=b+v-1`$ edges, so is a tree. Thus there are no repeated labels in a block or two common labels between a pair of blocks. Some pair shares a treatment since $`b\ge2`$. Conversely a star with the stated private labels is connected by within-block differences from the common treatment. These observations recover the parts of Jin and Morgan's Lemma 2.1 and Corollaries 2.2–2.4 used below.

## 2. The single-block problem is exact

For position $`s`$ define
```math
F_s(z)=\sum_{i\ne s}z_i^2,\qquad
L_s=\max_{\mathbf1^Tz=0,\ z\ne0}Q(z)/F_s(z).
\qquad\text{(3)}
```
The free entries $`z_i`$ for $`i\ne s`$ determine $`z_s=-\sum_{i\ne s}z_i`$. Thus $`F_s>0`$ on nonzero contrasts and $`L_s=\lambda_{\max}(\Gamma_s)`$, where
```math
(\Gamma_s)_{ij}=R_{ij}-R_{is}-R_{sj}+R_{ss},\qquad i,j\ne s .
\qquad\text{(4)}
```
This is the scaled covariance of differences from position $`s`$, with no further normalization. Maxima exist on the free unit sphere.

In fact, for **any common positive definite block matrix** $`R`$,
```math
\min_D E(D)=\min_s L_s=:L_*.
\qquad\text{(5)}
```
For a star with anchors $`s_p`$, every free observation has a unique treatment. Hence
```math
\|m\|^2=\sum_p F_{s_p}(x_p)+\left(\sum_p x_{p,s_p}\right)^2 .
```
Choosing every $`s_p`$ among minimizers gives $`E(D)\le L_*`$.

Conversely choose any two blocks sharing one treatment, at positions $`s,t`$. Take maximizers $`z,w`$ in (3) with $`F_s(z)=F_t(w)=1`$. Choose real $`A,B`$, not both zero, satisfying $`Az_s+Bw_t=0`$. Such a pair always exists, including when both entries vanish. Use $`Az,Bw`$ there and zero elsewhere. The shared coefficient vanishes. The remaining positions in those two blocks carry distinct labels, so (2) gives
```math
E(D)\ge\frac{A^2 L_s+B^2 L_t}{A^2+B^2}\ge L_* .
\qquad\text{(6)}
```
This proves (5). A star with the same anchor $`s`$ everywhere has value exactly $`L_s`$ by the same reasoning. This recovers Theorem 5.2 at the centre and shows precisely what this argument leaves of the wider conjecture, which is proved on a [later page](../saturated-blocks-central-treatment/proof.md). Unlike the sufficient condition in Theorem 5.4, (6) permits separate maximizing vectors.

## 3. Reflection places a minimizing anchor at the centre

Assume (1). In (4) the entries are
```math
d(|i-s|)+d(|j-s|)-d(|i-j|).
```
On the same side of $`s`$, monotonicity and nonnegativity suffice. On opposite sides, (1) applies to the sum of the distances, which is at most $`k-1`$. All entries are therefore nonnegative. Taking absolute values of the free coordinates and resetting the anchor to minus their sum preserves the denominator and can only increase the numerator. In particular choose a maximizer at a centre $`c`$ with $`F_c(z)=1`$, $`z_c<0`$, and $`z_i\ge0`$ otherwise.

First take $`s<c`$. Put $`M=s+c`$. Since $`s\le c-1`$ and $`2c\le k+2`$, we have $`M\le k+1`$. Pair $`i`$ with $`i'=M-i`$ whenever $`1\le i<M/2`$. These disjoint pairs cover positions through $`M-1`$ except for the possible fixed midpoint. Positions $`M,\ldots,k`$ are unmatched on the right. Sort each pair so the smaller entry goes to its left position. Call the result $`w`$. This permutes the coordinates, sends $`z_c`$ to $`s`$, and preserves both the zero sum and $`F_s(w)=F_c(z)`$.

We check $`Q(w)\ge Q(z)`$ by grouping its terms.

* Diagonal terms in total and each product within a pair are unchanged. A fixed midpoint has equal correlations to partners. Products among unchanged positions stay fixed.
* For two pairs with left indices $`i,j`$, write their entries as $`(x,y),(u,v)`$ from left to right. The same-side coefficient is $`a=\rho_{|i-j|}`$, and the cross coefficient is $`b'=\rho_{M-i-j}\le a`$ since $`2\max(i,j)\le M`$. The interaction, counting one order, is
  ```math
  b'(x+y)(u+v)+(a-b')(xu+yv).
  ```
  Sorting increases the second product sum by zero if already aligned and by $`|x-y||u-v|`$ if oppositely ordered. This works for signed entries.
* An unmatched $`j\ge M`$ has $`z_j\ge0`$. It is closer to $`i'`$ than to $`i`$. When swapped, the pair gains
  ```math
  z_j(\rho_{j-i'}-\rho_{j-i})(z_i-z_{i'})\ge0
  ```
  in this order. The reverse order gives the same gain.

This proves $`L_s\ge L_c`$. For $`s>c`$, reverse the entire line by $`i\mapsto k+1-i`$, apply the proved case, and reverse back. Reversal preserves the kernel and maps a centre to a centre. In particular for $`k=2h`$ the two central anchors $`h,h+1`$ give identical values. Moving between them has $`M=k+1`$ in the leftward orientation, so there is no unmatched term. No half-integer position was introduced. We have proved the extension by (5).

There is also a direct proof of the bound used in Lean. Begin with **any** central contrast, apply the absolute-value operation once, and transport the result separately to $`s,t`$. Subtract the two block copies. Their anchors agree exactly before subtraction, the squared treatment norm is twice the original free norm, and the variance is at least twice the original quadratic form. Thus any variance bound valid for a competitor holds blockwise at every centre and hence on the entire central star.

## 4. Equality and the AR(1) specialization

Under (1) the maximizing vectors in (6) may always be chosen nonnegative on their free positions, so both anchor entries are strictly negative. Thus one can take both multipliers nonzero. Any star using a position with $`L_s>L_*`$ is strictly worse by pairing that block with another.

A layout that is not a star has two disjoint blocks. Indeed, if every pair intersects, fix two with common label $`a`$. Any other block missing $`a`$ would give a second path between those two blocks via its two intersections, contradicting the tree property. Once all blocks contain $`a`$, no other label can repeat.

For disjoint blocks use their unique path in the tree,
```math
B_0, a_1, B_1,a_2,\ldots,B_{m-1},a_m,B_m,\qquad m\ge2 .
```
Choose the maximizers and multipliers as in (6) for the **end** blocks, anchoring at $`a_1,a_m`$ respectively. Write $`Az_s=H=-Bw_t\ne0`$. In each internal block $`B_j`$ put weights $`-H,+H`$ on $`a_j,a_{j+1}`$ respectively and zero elsewhere. Each block is balanced and every path label cancels. The free end labels are distinct and none is a path label by acyclicity. The squared treatment norm remains $`A^2+B^2`$, while each internal block contributes a strictly positive extra variance by positive definiteness. Thus $`E(D)>L_*`$. Under (1) the complete equality rule is exactly stars using minimizing positions.

For AR(1) positive definiteness follows, for example, by forming $`Y_1=U_1`$ and $`Y_i=rY_{i-1}+\sqrt{1-r^2}\,U_i`$ from uncorrelated variables of unit variance. The recursion gives the stated correlations and its triangular coefficient matrix is invertible. The slack in (1) is $`(1-r^a)(1-r^b)`$. In fact for free $`i,j`$,
```math
(\Gamma_s)_{ij}\ge (1-r^{|i-s|})(1-r^{|j-s|})>0
```
by the triangle inequality, using $`r^0=1`$. A maximizing free vector chosen nonnegative is then positive everywhere, since its product with $`\Gamma_s`$ is positive everywhere and is a positive multiple of that vector.

If $`0<r<1`$ and $`s`$ is noncentral, orient it to the left of the leftmost centre and take that centre for $`c`$. Then $`M\le k`$, so position $`k`$ is unmatched. The pair $`(s,c)`$ swaps, and its interaction with $`k`$ strictly increases because $`z_k>0`$, $`z_s>z_c`$, and $`r^{k-c}>r^{k-s}`$. All other changes are nonnegative. Thus $`L_s>L_c`$. At $`r=0`$, $`\Gamma_s=I+\mathbf1\mathbf1^T`$ for every position, giving $`L_s=k`$. This completes the theorem.

## Attribution and scope

The connectedness facts, difference matrices, central-star benchmark and two-block approach are from Jin and Morgan, §§2 and 5. Their §6 records the conjecture, and the post-acceptance addendum addresses different criteria. The absolute-value step, reflected sorting, subadditivity condition, separately scaled block maximizers and equality cases are new here as far as we know. The uncorrelated optimum and the small cases established by Jin and Morgan are prior work. No uniqueness or numerical result is needed to infer the main assertion from the Lean theorem.
