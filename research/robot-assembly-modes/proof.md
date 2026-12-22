# Counting and separating the assemblies of a pinned polygon

Proofs of Theorems 1 and 2 of the [main page](README.md). "Generic" means outside the zero set of some polynomial that is not identically zero, so the exceptions have probability zero for randomly chosen real data. What was known before is in [PRIOR_WORK.md](PRIOR_WORK.md).

## 1. Model and theorem

Write $`D(v)=v_x^2+v_y^2`$, using the bilinear Euclidean form even over $`\mathbb C`$. Put $`C_i=P_i`$ and $`X_i=P_{n+i}`$ in [Marchi et al., §3.2](https://doi.org/10.3390/machines9010007). The pins $`C_i`$ are fixed after actuation. A configuration is an ordered list of complex plane points $`X_1,\ldots,X_n`$ satisfying, with cyclic indices,
```math
D(X_i-C_i)=r_i,\qquad D(X_i-X_{i+1})=t_i.                    \tag{1}
```
Here $`r_i=d_i^2`$ and $`t_i=l_i^2`$ are squared lengths. All labels are retained. We take no quotient by motions or reflections, impose no collision, convexity or crossing filter, and prescribe no diagonals. In particular both triangle orientations count for $`n=3`$. For larger $`n`$ the platform is a hinged polygon. We count joint locations, with no extra choices of angle representatives or sheet of a radical. The scalar tested below is exactly
```math
s=s_{2,n+1}=D(X_1-C_2).
```
The side closed in the paper's (7) has squared length $`t_n`$.

**Theorem 1.** For each $`n\ge3`$, on a nonempty Zariski open subset of the $`4n`$ parameters (the two coordinates of each pin and all $`r_i,t_i`$), (1) has
```math
N_n=2^{n+1}-4
```
solutions, all simple. Their $`s`$ values are pairwise distinct. Thus the monic generator of the univariate elimination ideal in this scalar has degree $`N_n`$. It is irreducible over the rational function field of the free parameters with complex constants.

More strongly, the count and simplicity hold for **any fixed distinct real pins**, with generic $`(r,t)`$. Separation holds for such fixed pins if they are not all collinear. For collinear pins the scalar has exactly $`N_n/2`$ distinct values for generic lengths. Statements about generic parameters mean outside a proper algebraic subset, which may depend on $`n`$ and on the fixed data. We prove the fixed-pin assertions also for complex pins with every pairwise squared distance nonzero.

The open conditions pull back to generic real robots with positive lengths. Squaring lengths is dominant, and equation (6) of Marchi et al. sets $`C_i=A_i+c_i(\cos\theta_i,\sin\theta_i)`$. Allowing the base coordinates $`A_i`$ to vary makes this surjective even with the first links and angles fixed. One can use unit direction coordinates in place of angles. The meaning for generic designs and then generic inputs follows by applying the nonvanishing conditions first as polynomials in the input coordinates and excluding designs where they vanish identically. Real positive data are Zariski dense. The assertions do not require a particular procedure of repeated squaring to output a polynomial free of extraneous factors.

## 2. Compactification and the boundary

Fix pins with all pairwise distances squared nonzero. Use isotropic coordinates $`(x+\mathrm i y,x-\mathrm i y)`$, so $`D(u,v)=uv`$ in these coordinates. Write $`C_i=(a_i,b_i)`$. Both the $`a_i`$'s and the $`b_i`$'s are separately pairwise distinct. For $`r_i\ne0`$ the first equations of (1) identify their product of circles isomorphically with the torus by
```math
X_i=(a_i+z_i,b_i+r_i/z_i).
```
For $`j=i+1`$, write $`A_i=a_i-a_j, B_i=b_i-b_j`$. The side equation after multiplication by $`z_i z_j`$ becomes
```math
F_i=(A_i+z_i-z_j)(B_i z_i z_j+r_i z_j-r_j z_i)-t_i z_i z_j=0.       \tag{2}
```
Bihomogenize to degree two in each of the two variables on $`Y=(\mathbb P^1)^n`$. Multiplication by a unit on the torus and the preceding isomorphism preserve local solution schemes.

Only the two constant corners $`0^n,\infty^n`$ occur on the boundary generically. Indeed, next to a zero, a finite nonzero site $`j`$ must have first coordinate $`a_j+z_j=a_i`$ of that boundary neighbor $`i`$. Next to infinity it must have $`b_j+r_j/z_j=b_i`$. These claims follow by setting the boundary variable to zero or taking its leading coefficient. Adjacent zero and infinity are impossible since the mixed corner coefficients are $`-r_i,-r_j`$. This proves the assertion for boundary-only assignments.

Otherwise take a maximal run of $`k`$ torus sites between boundary sites, possibly with the same boundary site at both ends. For $`k\ge2`$ its two endpoint variables are fixed by the neighbors. With pins and radii fixed, the $`k-1`$ internal squared lengths are functions of just $`k-2`$ free coordinates, so their image has proper Zariski closure. For $`k=1`$ the neighbors are distinct. Two zeros or two infinities prescribe inconsistent coordinates. A zero at $`h`$ and infinity at $`m`$ would force
```math
r_j=(a_h-a_j)(b_m-b_j).                  \tag{3}
```
Exclude these finitely many values. There are only finitely many boundary patterns, proving the claim. This argument also works with radii fixed outside (3) and zero, for generic sides.

Compute the local length at $`0^n`$. Put $`z_i=r_i u_i`$ and divide row $`i`$ by $`r_i r_j A_i`$. The result is
```math
(1+(r_i u_i-r_j u_j)/A_i)(u_j-u_i+B_i u_i u_j)
                        -(t_i/A_i)u_i u_j.
```
The first $`n-1`$ equations solve successively in formal series for $`u_2,\ldots,u_n`$ with $`u_i=u_1+O(u_1^2)`$, since each linear part is $`u_j-u_i`$. Replace the last row by the sum. Its linear terms cancel identically and its coefficient of $`u_1^2`$ after substitution is
```math
\sum_i (B_i-t_i/A_i)=-\sum_i t_i/A_i\ne0            \tag{4}
```
generically. Thus the completed local ring has length two, and so does the local ring (completion preserves finite length and dimension). Swapping the isotropic coordinates replaces $`z_i`$ by $`r_i/z_i`$ and interchanges $`A_i,B_i`$, giving length two at $`\infty^n`$ by the same proof.

## 3. Proper intersection and simplicity

For fixed pins and nonzero radii, the torus maps to the side parameter space $`\mathbb A^n`$ by the squared side lengths. If the map is not dominant the generic fiber is empty. If dominant, the source and target have equal dimension, so the generic fiber is finite, and on a dense open the fibers are reduced in characteristic zero. For clarity, the coordinate algebra after passage to the target fraction field is then a finitely generated domain of transcendence degree zero, hence a finite separable field. Clearing denominators in monic relations makes it finite over an open set. Choosing a field basis from the algebra, clearing the finitely many further denominators to obtain a free basis, then inverting the nonzero trace discriminant gives reduced fibers there. The argument works also over generic radii and pins by including these as unchanged coordinates on both sides.

Thus on a common dense open the compact intersection is zero dimensional, even if the torus were empty. In the Chow ring $`\mathbb Z[H_1,\ldots,H_n]/(H_i^2)`$ of $`Y`$, where $`H_i`$ imposes a point in factor $`i`$, the intersection number is the coefficient of $`\prod_i H_i`$ in
```math
\prod_i(2H_i+2H_{i+1}).
```
Here we use multihomogeneous Bézout, equivalently the divisor intersection formula on a product of projective lines. It counts scheme lengths because at every isolated intersection the $`n`$ local equations form a system of parameters in a regular local ring of dimension $`n`$, hence a regular sequence. The point-class product has degree one. Selecting one factor at each edge to cover every site once forces all choices clockwise or all counterclockwise. The degree is therefore $`2^{n+1}`$. Subtracting the two corner contributions leaves $`N_n>0`$. This rules out the empty alternative and proves dominance, finiteness and simplicity. The argument already gives the count for generic sides with any fixed radii as allowed in §2.

## 4. Separation even for fixed pin locations

We prove the stronger statement with pins and radii fixed as in §2 and generic sides. Work over an algebraically closed field of constants containing the fixed data, in characteristic zero. By dominance, every solution over the geometric generic side parameters has the $`X_i`$ independently generic on their respective circles. Indeed, the $`n`$ side values already have transcendence degree $`n`$ and belong to the field generated by the $`n`$ circle parameters of that solution. We will repeatedly use that an independently generic point of one of these circles lies on no line defined over the algebraic closure of the field of the other points. Each circle is irreducible and spans the plane, as is also clear from its torus parametrization.

Suppose $`Y_i`$ is a second solution with the same $`s`$, allowing equality of solutions for now. We return to Cartesian coordinates. Two circles of nonzero squared radii intersect in a finite set unless identical, by subtraction and irreducibility. The square $`s`$ is generically nonzero, since distance squared to the distinct pin $`C_2`$ is nonconstant on the first circle. The pair of pins $`C_1,C_2`$ thus makes $`Y_1`$ algebraic over $`X_1`$ (fixed constants understood). Successively for $`2\le i\le n-1`$, the two circles centered at $`C_i,Y_{i-1}`$ with squared radii $`r_i,t_{i-1}`$ give
```math
Y_i\text{ algebraic over } X_1,\ldots,X_i.          \tag{5}
```
They cannot be identical since $`t_{i-1}`$ is generic. In particular these choices do not use $`X_n`$.

Write $`U=X_n-C_n`$, $`V=Y_n-C_n`$, and $`p_k=X_k-C_n, q_k=Y_k-C_n`$ for $`k=1,n-1`$. Subtraction using $`D(U)=D(V)=r_n`$ gives
```math
2q_k^T V=2p_k^T U+D(q_k)-D(p_k),\qquad k=1,n-1.
```
The two $`p_k`$ are independent vectors by independent genericity. So are the $`q_k`$, since any nontrivial dependence over the algebraic closure of the first $`n-1`$ points would force a line condition on $`U`$. Consequently $`V=MU+b`$ with $`M`$ invertible and coefficients over that same field. The degree at most two polynomial $`D(MU+b)-r_n`$ vanishes on the entire circle, hence is a scalar multiple of $`D(U)-r_n`$. Comparing linear terms gives $`M^Tb=0`$, so $`b=0`$. The constant terms and $`r_n\ne0`$ give scalar one, hence $`M^TM=I`$. The two linear equations now give $`Mp_k=q_k`$. Thus an isometry $`H`$ fixing $`C_n`$ takes $`X_i`$ to $`Y_i`$ at $`i=1,n-1,n`$.

There are at most two isometries fixing $`C_n`$ and sending $`X_1`$ to $`Y_1`$, because $`D(p_1)\ne0`$ and the map on the one-dimensional perpendicular has at most two choices. Hence $`H`$ is algebraic over $`X_1`$ alone. The equality
```math
D(HX_{n-1}-C_{n-1})=D(X_{n-1}-C_{n-1})
```
forces $`H`$ to fix $`C_{n-1}`$. Otherwise subtracting the two squared distances to $`H^{-1}C_{n-1}`$ and $`C_{n-1}`$ gives a line condition on the independently generic $`X_{n-1}`$. This works also at $`n=3`$. The isometry is now constant, either the identity or reflection in the line through $`C_{n-1},C_n`$, since their difference is nonisotropic.

Descend from $`i=n-2`$ to 1. Given $`Y_{i+1}=HX_{i+1}`$, the edge equality gives
```math
D(H^{-1}Y_i-X_{i+1})=D(X_i-X_{i+1}).
```
By (5) and independent genericity of $`X_{i+1}`$, this implies $`Y_i=HX_i`$. The spoke equality then forces $`H C_i=C_i`$, again by subtracting squared distances on a circle. Thus the entire ambiguity is the pointwise stabilizer of the pins. For noncollinear pins it is trivial. For collinear pins reflection gives a distinct partner to every generic solution, preserving $`s`$.

These conclusions descend to a Zariski open set of data. For example, pairs of distinct solutions with equal scalar, excluding also the reflected pairs in the collinear case, form a constructible incidence set. Its image is constructible by elimination and misses the geometric generic point, so its closure is proper. Fixed configurations of the reflection are excluded the same way. All arguments apply over the algebraic closure of the parameter field of the pins and radii as well. In particular they prove the free-parameter statement.

On a reduced finite fiber the kernel of evaluation in the variable $`S`$ is generated by the product of $`S-s(X)`$ over **distinct values**. This follows from the Chinese remainder theorem. Over the generic parameter field the coordinate algebra before scalar extension is a field by §3, so this generator is irreducible there. In the separating case it is the minimal polynomial of a primitive element. In particular one can recover all coordinates by polynomials in that element over the parameter field. This proves Theorem 1.

**Fixed-radius consequence.** The whole argument applies to arbitrary fixed positive leg lengths if the real pins are distinct and each consecutive triple is noncollinear. In (3) the imaginary part of the right side is, up to sign, the oriented parallelogram area of the two displacements from $`C_j`$. In particular a regular pin polygon with equal legs has the full count and separation for generic independent side lengths.

## 5. Sharp real maximum for every n

**Theorem 2.** There is a nonempty Euclidean open set of positive real data with all $`N_n`$ configurations real, simple and separated by $`s`$. This is the maximum among finite generic fibers. Even before requiring separation one can attain the full number of simple real assemblies with identical unit legs.

Here and below the count ignores collisions. The proof constructs neighborhoods, with no optimization or numerical root tests. [Marchi et al.](https://doi.org/10.3390/machines9010007) already report all-real examples for $`n=3,4,5`$, and there are older ones for $`n=3`$, see [PRIOR_WORK.md](PRIOR_WORK.md).

### 5.1. A reducible starting system

Identify the real plane with $`\mathbb C`$ for this construction. Choose nonzero complex displacements $`d_i=a_i-a_{i+1}`$ summing to zero, with $`|d_i|<1`$. Here $`d_i`$ is local notation for a pin displacement, distinct from the leg length notation of §1. Take $`b_i=\overline{a_i}`$, $`r_i=1`$, $`t_i=|d_i|^2`$. Real points on a spoke circle correspond exactly to $`|z_i|=1`$. For an edge with variables $`z,w`$, (2) factors as
```math
(z-w)\big((1+\overline d_i z)w-(z+d_i)\big)=0.
```
Thus each step is either the identity or
```math
T_i(z)=\frac{z+d_i}{1+\overline d_i z},\qquad
M_i=\begin{pmatrix}1&d_i\\\overline d_i&1\end{pmatrix}.       \tag{6}
```
These fractional linear maps preserve the unit circle and have no pole there. The two choices meet precisely at the two fixed points $`\pm d_i/|d_i|`$ of $`T_i`$.

A word selects a subset of indices for the nonidentity steps, taken in traversal order. Its product matrix $`M`$ (later steps on the left) has form
$`\left(\begin{smallmatrix}u&v\\\bar v&\bar u\end{smallmatrix}\right)`$ and positive determinant. We seek displacements with
```math
(\mathrm{tr} M)^2>4\det M                      \tag{7}
```
for every nonempty word. This gives two simple fixed points, both on the unit circle. Indeed the eigenvalues are real distinct with distinct absolute values. For $`J=\mathrm{diag}(1,-1)`$, one has $`M^*JM=(\det M)J`$. Neither eigenvalue has square equal to the determinant, so both eigenlines are null for $`J`$, as claimed. The corresponding fractional linear derivatives are ratios of distinct eigenvalues and are different from one.

### 5.2. Simultaneously making the words hyperbolic

For $`n=3`$ or $`n\ge5`$ take unit complex numbers $`e_i`$ summing to zero with no two parallel over $`\mathbb R`$. An odd regular set of $`n`$-th roots of unity works for odd $`n`$. For even $`n\ge6`$ take a regular triple and a rotated regular set of size $`n-3`$, avoiding the finitely many forbidden rotations. Put $`d_i=\rho e_i`$ for common $`\rho<1`$ close to 1. At $`\rho=1`$, each matrix is the rank-one outer product of $`(e_i,1)^T`$ with its conjugate transpose. The trace of a word is the product of inner products around its cyclic list, none zero since no two directions are opposite. Its determinant is zero. By continuity and finiteness, (7) holds simultaneously for $`\rho<1`$ sufficiently close to 1.

For $`n=4`$ start with the directions $`1,\mathrm i,-1,-\mathrm i`$ in that order. Near this square choose the squared norms $`|d_i|^2=1-\epsilon c_i`$ with $`(c_1,c_2,c_3,c_4)=(1,2,3,5)`$ and $`\epsilon>0`$ small. One can preserve closure continuously, since varying the first two angles gives independent derivatives $`\mathrm i,-1`$ of the sum at the square. A singleton satisfies (7) directly. For any pair $`d,e`$, half the trace is $`1+\Re(d\bar e)\ge1-|d||e|`$, whose square exceeds $`(1-|d|^2)(1-|e|^2)`$ since the difference for the lower bound is $`(|d|-|e|)^2>0`$. For a triple omitting index $`j`$, half the trace equals
```math
1+\sum_{h<k,\ h,k\ne j}\Re(d_h\overline d_k)
  =1+\frac{|d_j|^2-\sum_{h\ne j}|d_h|^2}{2}
  =\epsilon\left(\frac{\sum c_i}2-c_j\right).
```
This has nonzero linear coefficient and the determinant has order three. For the whole word the limiting rank-one trace is nonzero since consecutive directions, including last and first, are never opposite. This proves (7) for four as well.

### 5.3. Avoiding common branches

We can perturb within the strict conditions above, always preserving $`\sum d_i=0`$, so that the pins are distinct, no consecutive triple is collinear, no two displacements are parallel, and the following condition holds. For every $`i`$, **no nonempty word on the other indices**, read starting just after $`i`$, fixes either of $`\pm d_i/|d_i|`$.

To verify the last genericity assertion, take the resultant of the homogeneous binary fixed point equations of that word and $`T_i`$. It is polynomial in real and imaginary parts. For a proper nonempty subset of the other indices, specialize all selected displacements except one to zero. Choose that one and $`d_i`$ nonzero and nonparallel, then balance the sum with an unused displacement. The two fixed point sets are disjoint. For the subset of all other indices, keep two of them $`d,e`$ small and nonparallel, set the rest to zero and put $`d_i=-(d+e)`$. Their product has upper-right entry $`v=d+e`$ and upper-left entry $`u=1+e\bar d`$ or its conjugate. Its fixed point equation
```math
\bar v z^2+(\bar u-u)z-v=0
```
does not vanish at $`\pm v/|v|`$ since $`\Im u\ne0`$. These tests prove properness on the real linear space of closed displacements. The other exclusions are also proper polynomial conditions there, as seen by freely placing the pins. A finite union of such sets has empty interior.

For each word of size at least two, neither closed orbit can meet a branch intersection. If it did at step $`i`$, deleting that step would give exactly the forbidden fixed point for the remaining nonempty word. Thus the orbits give pairwise different assemblies. Each is simple. Locally the chosen factors solve successively for the next variable with nonzero derivative, and closure has a simple fixed point by (7). We have found
```math
2(2^n-1-n)
```
simple real assemblies. The empty word gives the diagonal family $`z_i=z`$, and singleton orbits already lie on it.

### 5.4. Splitting the diagonal family

Perturb the squared sides to $`t_i=|d_i|^2+\lambda h_i`$ with real $`h_i`$. At a unit $`z`$ away from the $`2n`$ branch intersections, solve each step locally for its output near the identity choice. By (2) and (6), for fixed input $`z`$ its derivative in $`\lambda`$ at zero is
```math
-\frac{h_i z^2}{\overline d_i z^2-d_i}.
```
The derivative of the composed return map is the sum of these expressions, since the unperturbed steps are identity maps on these neighborhoods. Subtract the input and divide by $`\lambda`$. The difference quotient extends analytically to zero, with value
```math
-z^2\frac{L_h(z)}{\prod_j(\overline d_j z^2-d_j)},\qquad
L_h(z)=\sum_i h_i\prod_{j\ne i}(\overline d_j z^2-d_j).   \tag{8}
```

At $`h=(1,0,\ldots,0)`$ the numerator polynomial $`L_h`$ has $`2n-2`$ distinct unit roots. For real $`h`$ near this choice they stay simple and on the circle. In fact $`L_h(z)/z^{n-1}`$ on the circle takes values in $`\mathrm i^{n-1}\mathbb R`$, since each factor divided by $`z`$ is purely imaginary. Thus the real implicit function theorem in the angle applies at each simple root. Take all $`h_i\ne0`$ so none is now a pole, by pairwise nonparallelism. Fix this $`h`$ before choosing $`\lambda`$.

Each simple zero in (8) produces a simple closed orbit for small nonzero real $`\lambda`$. To see reality directly, the local steps preserve the circle for real inputs by real implicit solution of the squared-distance equation in angles (the cleared factor is a nonzero multiple of that equation). The angular return difference divided by $`\lambda`$ at zero equals (8) divided by $`\mathrm i z`$. It too has simple zeros, so the real implicit function theorem applies. The undivided closure has nonzero derivative for small nonzero $`\lambda`$, giving simplicity of the whole system. Choose disjoint neighborhoods of these limiting orbits and the previously isolated ones, which also persist. All squared lengths stay positive. The total is
```math
2(2^n-1-n)+(2n-2)=N_n.
```
Simplicity persists on an open neighborhood. It meets the generic set of Theorem 1 even for these fixed pins and unit legs, by the fixed-radius consequence. This gives the claimed open set with all solutions real and separated, and proves sharpness. More generally even a special fiber cannot have more than $`N_n`$ isolated simple solutions, since any finite list of them persists to nearby generic data.

## 6. A resultant for the minimal polynomial

For free generic data one can actually construct the minimal polynomial by the path elimination in [CHECKS.md](CHECKS.md). Take homogeneous resultants in each eliminated variable. Start with $`H_2(z_1,z_2)=F_1`$ and form
```math
H_{i+1}(z_1,z_{i+1})=\mathrm{Res}_{z_i}(H_i,F_i)
\quad(2\le i<n),\qquad R(z_1)=\mathrm{Res}_{z_n}(H_n,F_n).
```
Use binary forms throughout, with bidegrees $`(2^{i-1},2^{i-1})`$ for $`H_i`$ and homogeneous degree $`2^{n+1}`$ for R, by homogeneity of resultants. For any fixed first site of an edge its equation in the second site is a nonzero binary form. At a boundary site this follows from (2), and at a torus site the output circle cannot coincide with the circle prescribed by that edge since $`r_{i+1}\ne t_i`$. Consequently for each starting coordinate the path forms are nonzero products up to scalars of edge forms evaluated on previous endpoints. Induction using the product formula proves that R vanishes precisely when the path closes in the compactification. In particular R is nonzero by finiteness.

The order of R at each corner parameter is at least two. For example, over the series ring in $`z_1`$ at zero, solve the first $`n-1`$ equations through the zero corner as in §2. The resulting endpoint series $`z_n(z_1)`$ is a root of $`H_n`$ by the resultant identities. Thus its monic linear factor divides that binary form over the series ring, by ordinary division in the endpoint coordinate followed by homogenization. Multiplicativity of the last resultant gives the factor $`F_n(z_n(z_1),z_1)`$, of order two by (4). At infinity work in the reciprocal charts, which change the homogeneous resultants by nonzero constants.

There are already $`N_n`$ different torus values of $`z_1`$, since s is a function of $`z_1`$ and separates. The full binary degree is now accounted for. In affine coordinates $`h(z)=R(z)/z^2`$ has degree $`N_n`$, nonzero constant and simple roots. The answer is the monic normalization in S of
```math
\mathrm{Res}_{z}\left(h(z),\,
B_1 z^2+(A_1B_1+r_1-S)z+A_1r_1\right).
```
Indeed the quadratic equals $`z(s-S)`$ on the first circle. Its leading and constant coefficients are nonzero, so the product formula gives exactly the required linear factors in S. This construction has no dependence on a choice of signs in nested radicals.

## Further results and checks

* [All possible real counts](real-counts.md) and [explicit certified examples](WITNESSES.md).
* [Equal lengths on regular pins](symmetry.md), where the simple quadratic obstruction (4) vanishes.
* [Rigid regular platforms, RPR legs and pinned graph extensions](extensions.md).
* [Independent finite-field checks and catalogue credits](CHECKS.md).
