# Second proof: the roots lost at the boundary

This is a second proof of (1) in [proof.md](proof.md). It does not use the large-frequency limit or the chamber count. It takes from that file only the choice of parameters in §1 and the Vandermonde identities in §6. The extension to off-diagonal data with a low-rank completion still uses §5 there. The compactification by two projective spaces is the one behind the bound of Baillieul and Byrnes (1982). The proof uses ordinary Chern classes, and it also gives the scheme structure at infinity and the number of roots lost at each component. A perturbation argument below explains the excess calculation even where boundary components meet.

## 1. Ambient equations and generic fibers

Let $`d=n-1`$, $`1\le r\le n`$, and work in
$`M=\mathbb P^d_x\times\mathbb P^d_y`$. Denote the two hyperplane classes by $`h,k`$ and their sum by $`H`$, using the same symbols in line bundles and on linear subspaces. In the notation of (2) take $`K=VV^t`$ with all minors up to order $`r`$ nonzero and $`b\in W`$ with every nonempty proper subsum nonzero. These are nonempty open conditions by §1 of the main proof.

For generic parameters the torus fiber is finite and simple, independently of the large-frequency argument. Indeed the morphism
```math
R_r\times(\mathbb C^*)^d\longrightarrow R_r\times W,\qquad
(K,z)\longmapsto (K,F(z))
```
uses $`z_n=1`$. At $`z_i=1`$ the derivative in logarithmic coordinates, dropping equation $`n`$, is twice a principal reduced weighted Laplacian with off-diagonal weights $`K_{ij}`$. For the all-ones matrix of rank one the reduced Laplacian is $`nI_d-\mathbf 1\mathbf 1^t`$, invertible. Thus for a dense open set of $`K`$ the map on the torus has image containing a complex open set in $`W`$ by the inverse function theorem. This proves dominance of the displayed morphism. The singular-Jacobian locus is proper closed in the irreducible source. Its image closure has strictly smaller dimension than $`R_r\times W`$, since source and image space have equal dimensions. Away from it all roots are simple, hence finite in number by finite type. The dense constructible image of the morphism itself contains a nonempty open subset.

Take the following $`2d`$ sections of $`\mathcal O(H)`$, indexed by $`i<n`$ in each group, and denote the combined section by $`f`$:
```math
G_i=x_i y_i-x_n y_n,\qquad
F_i^*=x_i V_i(V^t y)-y_i V_i(V^t x)-b_i x_n y_n .
```
The missing $`F_n^*`$ follows by summation. On the open set where the common value $`t=x_iy_i`$ is nonzero the equations $`G=0`$ give the quotient torus with $`[y]=[x^{-1}]`$, scheme-theoretically by solving for the ratios of $`y`$. The remaining equations are the original ones times a unit. The top intersection number of $`2d`$ bilinear equations is
```math
\int_M H^{2d}=\binom{2d}{d}.
```
Here and below we use the standard facts that hyperplane classes on $`\mathbb P^a\times\mathbb P^b`$ have ring $`\mathbb Z[h,k]/(h^{a+1},k^{b+1})`$ with $`\int h^a k^b=1`$, that total Chern classes multiply in exact sequences with $`c(\mathcal O(D))=1+D`$, and that a transverse section of a rank equal to the dimension has zero count the integral of the top Chern class. The latter is the intersection with the zero section, each transverse complex zero contributing one.

For completeness, when $`r=0`$ and all $`b_i\ne0`$ the torus has no solutions. In the first-drop case $`n=2,r=0`$, the two equations generate the ideal $`(x_1y_1,x_2y_2)`$ on $`\mathbb P^1\times\mathbb P^1`$, giving two reduced boundary points. We continue with positive rank.

## 2. Boundary ideal

Let $`Z`$ be the scheme in $`M`$ cut out by
```math
x_i y_i=0\quad(1\le i\le n),\qquad V^t x=V^t y=0.
\qquad\text{(7)}
```
Every point of $`Z`$ is a boundary zero of $`f`$. Conversely, at a boundary zero the supports $`S,T`$ of $`x,y`$ are disjoint, nonempty, and the vectors on them are full-support null vectors on opposite sides of $`K_{S,T}`$. By the block rank condition $`|S|,|T|\ge r+1`$, and $`V_S,V_T`$ have column rank $`r`$. Consequently $`V^t x=V^t y=0`$. This proves equality as sets. The boundary is empty if $`n<2r+2`$.

For the scheme assertion introduce the bundles
```math
E=\mathcal O(H)^{\oplus 2d},\qquad
A=\mathcal O(H)^{\oplus n}\oplus \mathcal O(h)^{\oplus r}
\oplus\mathcal O(k)^{\oplus r}
```
and denote the section (7) of $`A`$ by $`g`$. We have $`f=L g`$, using the bundle map $`L:A\to E`$ given in local coordinates by
```math
(t_1,\ldots,t_n,u,v)\longmapsto
\big((t_i-t_n)_{i<n},\ (x_i V_i v-y_i V_i u-b_i t_n)_{i<n}\big).
```
At **every** point of $`Z`$, this map is injective. In its kernel the $`t_i`$ coincide. The last group of equations extends to $`i=n`$, since the sum of all $`n`$ entries is zero there by (7) and $`b\in W`$. Summing on $`S`$ gives $`-t_n\sum_{i\in S} b_i=0`$, since $`V_S^t x_S=0`$. Hence $`t_n=0`$. On $`S`$ and $`T`$ the nonzero coordinates and the column ranks now give $`v=u=0`$. An invertible maximal minor gives a regular left inverse locally. Thus near $`Z`$ the ideals generated by $`f`$ and $`g`$ are equal, and $`Q=E/L(A)`$ is a vector bundle of rank $`m=n-2r-2`$ there when $`Z\ne\varnothing`$.

Suppose henceforth that $`m\ge0`$. For each **full** ordered partition $`S\sqcup T=[n]`$ of sizes $`p,q\ge r+1`$, (7) has a component
```math
Z_{S,T}=\mathbb P(\ker V_S^t)\times\mathbb P(\ker V_T^t)
\simeq\mathbb P^{a}\times\mathbb P^{b'},\qquad
a=p-r-1,\quad b'=q-r-1,\quad a+b'=m,
```
embedded by extending vectors by zero. Its full-support open subset is nonempty. Deleting any one row still leaves rank $`r`$, so no kernel lies in a coordinate hyperplane, and finitely many proper linear subspaces cannot cover it. The components exhaust the underlying set since unused indices may be assigned to either side. Their full-support subsets are disjoint, and the complement of these subsets has dimension less than $`m`$.

At such a full-support point, the equations $`x_i y_i=0`$ simply set the complementary coordinates to zero. The remaining independent linear equations on the two factors give a smooth scheme of dimension $`m`$, with $`dg`$ surjective. In particular at $`n=2r+2`$ every boundary component is a single **reduced point of local length one** for the actual equations $`f`$. There are $`\binom{2r+2}{r+1}`$ of them. More generally (7) has codimension $`n+2r`$ equal to its number of equations. In the regular local rings of $`M`$ this makes it a complete intersection by the Cohen–Macaulay criterion. Hence it has no embedded components and generic reducedness on each component implies reducedness everywhere. The following count only requires the smooth full-support description and injectivity of $`L`$ on the entire boundary.

## 3. Perturbation and excess

Choose a general section $`P`$ of $`E`$. Its image $`\bar P`$ in $`Q`$ has no zeros in the lower-dimensional part of $`Z`$, and is transverse to zero on each $`Z_{S,T}`$. To see this, the finite-dimensional vector space of all $`P`$ evaluates surjectively onto $`Q_z`$ for every $`z\in Z`$ because bilinear forms generate $`\mathcal O(H)`$ everywhere. The incidence of vanishing over a subset of dimension less than $`m`$ therefore has dimension smaller than the parameter space. Over a smooth component of dimension $`m`$ the incidence is a vector bundle of codimension $`m`$ in the product with the parameter space. Its projection has regular generic fibers by generic smoothness in characteristic zero (or the regular value theorem with Sard's theorem). Regularity of a value is exactly transversality of the section there, by differentiating the evaluation equation. This includes the case of an empty generic fiber. There are only finitely many components. For $`m=0`$ the quotient is the zero bundle and every component point counts once.

Consider $`f+\delta P`$ as $`\delta\to0`$. An isolated simple torus zero persists uniquely. Near any point of $`Z`$ split the fibre of $`E`$ using the full-rank minor of $`L`$. The perturbed equations in this frame have the form
```math
g+\delta P_1=0,\qquad \delta P_2=0,
```
with $`P_2`$ representing $`\bar P`$. A limiting zero at the boundary must have $`P_2=0`$. Each such point lies on the smooth part of exactly one component. After canceling $`\delta`$ in the second group, the system at zero parameter has invertible derivative there, by surjectivity of $`dg`$ and transversality along its kernel. This gives exactly one simple perturbation branch by the implicit function theorem. Compactness of $`M`$ excludes further zeros, by taking subsequences as in the main proof. Thus the perturbed section for small nonzero parameter is transverse, and its total zero count is $`\int_M H^{2d}`$. No correction from intersections of components is needed.

On each component the lost count is consequently
```math
\int_{Z_{S,T}} c_m(Q)
=[h^a k^{b'}]\frac{(1+h+k)^{n-2}}{(1+h)^r(1+k)^r},\qquad\text{(8)}
```
by the exact sequence defining $`Q`$. The exponent is $`2d-n=n-2`$.

## 4. Evaluation

To take the degree $`m`$ part in (8), use a degree marker $`z`$. For a series $`D`$,
```math
[z^m]D(z)=[z^m]\,(1-zH)^{m-1}D\left(\frac{z}{1-zH}\right).
```
This holds on monomials $`z^i`$. For $`i<m`$ the remaining polynomial has degree $`m-1-i`$, for $`i=m`$ the coefficient is one, and higher terms do not enter. Apply it to
$`D(z)=(1+zH)^{m+2r}/((1+zh)^r(1+zk)^r)`$.
Thus (8) equals
```math
[h^a k^{b'}]\frac1{(1-h-k)(1-h)^r(1-k)^r}
=\sum_{j\ge r}\binom{p-1}{j}\binom{q-1}{j}.
```
For the last equality expand $`1/(1-h-k)`$ as
$`\sum_{l\ge0}(hk)^l/((1-h)^{l+1}(1-k)^{l+1})`$ and set $`j=r+l`$. The sum vanishes for sizes without components. Subtracting these losses from $`\binom{2n-2}{n-1}`$ gives exactly (1) by the two Vandermonde convolutions in §6 of the main proof. This computation determines the higher losses with multiplicities, without the chamber count.

For one pair of sizes the number in the last display has occurred before as a loss of degree, when a Segre variety is projected from a coordinate subspace. See [PRIOR_WORK.md](PRIOR_WORK.md).
