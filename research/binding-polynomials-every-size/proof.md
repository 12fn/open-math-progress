# Counting decoupled molecules

**Results.** Equality with the mixed-volume bound fails in general. Ren, Martini and Torres ask for the count in Question 6.1 and discuss mixed-volume equality conditionally. Their explicit conjecture there concerns $`(4,3)`$. [Part II, the counterexample](strict-loss.md), proves strict loss whenever both sizes are multiples of five at least 240. Sections 1 and 5 here supply the parameter chart and descent used there. Part I below gives a uniform exact count when either size is three. Section 7 relates the two mixed volumes for arbitrary sizes.

## Part I. Three sites of one type

**Theorem.** For every integer $`n\ge 1`$, a generic complex binding polynomial of bidegree $`(n,3)`$ with constant term 1 has
```math
\boxed{\displaystyle N(n,3)=2n!\sum_{P,Q\in S_n}|\det(I+P+Q)|}
```
distinct decoupled molecules up to site relabeling, with permutations represented by permutation matrices. For each opposite-edge assignment the degree is $`D(n,3)=N(n,3)/(6n!)`$, equal to the lattice mixed volume of its reduced system. All solutions are simple. The same results hold after interchanging the ligands.

We use the cross-interaction model of Definitions 2.4–2.5 and §5.1 of [Ren, Martini and Torres](https://arxiv.org/pdf/1711.06865#page=4), including empty subsets for the axes and taking the interaction product over $`i\in I`$, $`j\in J`$. The margin reduction and pairing extend [the four-by-three proof](../four-by-three-binding-sites/README.md). The key choice is to vary the row products of a rescaled array while keeping the ratios in each pair fixed. A concavity argument then determines the orders of all columns at once.

## 1. Edges, parameters and complementary equations

Generic means on a nonempty Zariski open subset of the coefficient space with $`A_{00}=1`$. Write $`N(n,m)`$ for the number of site orbits and $`M(n,m)`$ for the mixed volume after the margin reduction below. Thus $`D(n,3)=M(n,3)`$ by the theorem.

For now take $`n,m\ge 1`$, with row set $`R=[n]`$ and column set $`C=[m]`$. A subscript set denotes a product, e.g. $`g_I=\prod_{i\in I}g_i`$. For a matrix use $`w_{I,J}=\prod_{i\in I,j\in J}w_{ij}`$. Write
```math
 A_{ab}=\sum_{|I|=a,\ |J|=b}g_I h_J w_{I,J},\quad
 r_i=w_{\{i\},C},\quad c_j=w_{R,\{j\}},\quad
 u_i=g_ir_i,\quad v_j=h_jc_j.
```
The axis polynomials are $`\prod_i(1+g_i X)`$ and $`\prod_j(1+h_j Y)`$. The opposite edges are $`h_C\prod_i(1+u_iX)`$ and $`g_R\prod_j(1+v_jY)`$. Nonvanishing of $`A_{n,m}`$ excludes every zero parameter. Generic edges yield distinct factors within each list. Fix the orders of $`g,h`$. There are $`n!m!`$ ways to assign $`u,v`$ and they impose exactly the compatibility $`\prod_i r_i=\prod_j c_j`$.

The ordered target consists of $`g,h,r,c`$ subject to that one equality in the torus, and the $`(n-1)(m-1)`$ free interior targets $`y_{ab}`$. It is irreducible. On the interaction fiber choose the upper left $`(n-1)\times(m-1)`$ entries freely. Remaining entries are determined by division, with agreement at the last corner. These are integral Laurent coordinates. A weight on them corresponds to a real matrix $`L`$ with zero row and column sums, by completing the weight block additively with those sums. A rectangle has weight $`L(I,J)=\sum_{i\in I,j\in J} L_{ij}`$, unchanged under double complementation.

Use maximizing conventions. For any nonzero such $`L`$ and interior size $`(a,b)`$ the maximum is strictly positive. The average is zero, and if all rectangle sums vanished, comparing sets differing in one row would show that all $`b`$-sums of any row difference vanish. Comparing sets differing in one column shows the entries of the difference are constant, hence zero. Identical rows with zero column sums force $`L=0`$. Thus the target term disappears in every proper initial system.

Set $`d_i=1/(g_i^2 r_i)`$, $`e_j=1/(h_j^2 c_j)`$, and $`K=g_Rh_C\prod_i r_i`$. Then
```math
 g_{I^c}h_{J^c}w_{I^c,J^c}=K d_I e_J g_I h_J w_{I,J}.
```
Indeed $`w_{I^c,J^c}=(\prod_i r_i)w_{I,J}/(r_I c_J)`$. For $`m=3`$ take $`J=\{j\}`$ and put $`t_{ij}=g_i w_{ij}`$, $`T_{Ij}=\prod_{i\in I}t_{ij}`$. The equations at each $`1\le k<n`$, after dividing the second one by $`K`$, become
```math
 \sum_{|I|=k,j} h_j T_{Ij}=y_{k1},\qquad
 \sum_{|I|=k,j} h_j d_I e_j T_{Ij}=y_{n-k,2}/K.\qquad\text{(1)}
```
Any two distinct term columns $`h_j(1,d_Ie_j)^t`$ are independent generically. Indeed varying $`g,h`$ alone with margins fixed separates the monomials for any different indices. We impose all these finitely many open conditions. The products in the new array are
```math
 \prod_j t_{ij}=p_i=g_i^3 r_i=g_i/d_i,\qquad
 \prod_i t_{ij}=q_j=g_R c_j.\qquad\text{(2)}
```
When $`n=1`$ the empty reduced system has count 1, giving the formula. Assume $`n\ge2`$.

## 2. A lemma on three lists

Let $`B`$ be an $`n\times 3`$ real array with zero column sums. At rank $`k`$ compare all sums of $`k`$ entries in a single column. Suppose at each $`1\le k<n`$ at least three indices $`(I,j)`$ maximize the sum. Then **the three sorted columns are identical**.

For each column let $`F_j(k)`$ be its top $`k`$ sum, including $`F_j(0)=F_j(n)=0`$. The first differences are nonincreasing. Put $`M(k)=\max_j F_j(k)`$. At an index where $`2M(k)>M(k-1)+M(k+1)`$, every attaining column has a strict drop between its $`k`$th and $`(k+1)`$st entries, hence just one maximizing set. All three columns must attain there. Include both endpoints in the list of these common indices. Between any two successive ones $`M`$ is discretely convex, hence below or on the chord. Each $`F_j`$ is concave, hence above or on the same chord. They therefore agree everywhere. Taking differences proves the lemma.

In particular, for a nonzero array satisfying the lemma the maximum at every interior rank is positive. A sorted nonconstant zero-sum list has positive proper prefix sums, since equality of the prefix and suffix averages would force all entries equal.

The [Lean proof](lean/ThreeLists.lean) gives an alternative argument for the equality of all prefix sums. For one column consider $`M-F_j`$. Where this gap is positive, three winners include two from the same column, implying $`2M(k)\le M(k-1)+M(k+1)`$ by moving one element from one winning set to the other. Thus the nonnegative gap is convex wherever positive and has zero endpoints, so vanishes. In Lean the lists are arbitrary real entries. The hypotheses specify their attained size-$`k`$ maxima, global upper bounds, endpoint equality, and an injection of three winning indices for each interior rank. Equal sorted entries follow in the paper by subtraction. See [Running the checks](README.md#running-the-checks). No algebraic geometry is formalized.

## 3. Deformation and exclusion of every proper initial system

Let $`H=\{z\in\mathbb R^n:\sum z_i=0\}`$. Choose $`\lambda\in H\cap\mathbb Z^n`$ outside the following finite union of proper subspaces. For every sum $`A=P_1+P_2+P_3`$ of permutation matrices, exclude $`A(H)`$ if the restriction to $`H`$ is singular, and exclude each $`A(H\cap\{z_i=z_l\})`$ for $`i\ne l`$. Such integers exist since the integer lattice is Zariski dense in $`H`$ (a polynomial vanishing on an integer grid vanishes successively in each variable). In particular $`\lambda\ne0`$.

Start at a generic ordered target over $`\mathbb C`$, with parameters denoted by a superscript $`0`$. In the field of complex Puiseux series in $`s`$, change only
```math
 g_i=g_i^0 s^{-\lambda_i},\qquad r_i=r_i^0 s^{2\lambda_i}.
```
This preserves compatibility, $`g_R`$, $`K`$, $`d,e,h,q`$, and both right sides of (1). It changes $`p_i`$ to $`p_i^0 s^{-\lambda_i}`$. We call the negative of the lowest exponent the weight. The Newton–Puiseux theorem gives an algebraically closed field of characteristic zero. 

For each fixed constructible condition on the irreducible ordered target, either it or its complement contains a nonempty open. Inside that open choose a nonempty principal open. At any start in this principal open its defining regular function on the deformed parameters is a Laurent polynomial in $`s`$ nonzero at $`1`$, hence nonzero in the Puiseux field. Constructible descriptions of existence of torus roots, including singular roots, remain valid over algebraically closed extensions by quantifier elimination. Thus for generic starts each such condition at the deformed point has its generic truth value. We need only finitely many conditions, since there are finitely many tuples of initial supports.

For any array $`t`$ satisfying (2) let $`B`$ be its weights. Then the column sums are zero and the row sums are $`\lambda`$. At every interior rank the maximum in $`B`$ is positive since some column is nonconstant. For a solution of (1), at least three indices must attain the maximum at each rank. Otherwise the leading equations would annihilate a vector of one or two nonzero monomials, contradicting independence. By the lemma we can write
```math
 B_{\cdot j}=P_j z,\qquad z\in H,\qquad
 \lambda=(P_1+P_2+P_3)z,\qquad\text{(3)}
```
with $`z`$ decreasing. By choice of $`\lambda`$, the restriction of the sum to $`H`$ is invertible and $`z`$ is strictly decreasing.

The same reasoning excludes a root of **any** proper initial system at the deformed target. Take such a system for a fixed nonzero $`L`$ as in Section 1. It keeps the $`L`$-maximizers of each rank and omits the right sides. If it had a solution, take its $`B`$ as above. Comparing $`B`$ within the retained sets requires at least three simultaneous winners at each rank, again by independence. For every sufficiently small $`\epsilon>0`$ these winners are exactly the maximizers for $`L+\epsilon B`$, by finiteness. This array has column sums zero and row sums $`\epsilon\lambda`$. By the lemma its sorted list is $`z_\epsilon`$ and
```math
 \epsilon\lambda=(P_1+P_2+P_3)z_\epsilon.
```
Only finitely many sums of permutations occur and each occurring restriction is invertible. Thus $`z_\epsilon=O(\epsilon)`$, forcing $`L=0`$ on passing to the limit. This contradiction proves generic boundary exclusion.

The support used here is the reduced Laurent support. For $`m=3`$ the terms within each sum are distinct as characters up to constants, since their restrictions to zero-margin weights are the tensors of $`\mathbf 1_I`$ and $`\mathbf 1_{\{j\}}`$ modulo constant vectors in the two factors. Different singleton columns are nonproportional modulo constants, and for the same column two equal classes of fixed-size sets coincide.

By Bernstein's Theorems A and B(a) in the 1975 original, absence of common torus zeros for all nonzero initial weights implies that all torus roots are isolated and their total multiplicity equals the mixed volume. Negating the weights converts our maxima to minima. This applies both generically and, by the field argument below, over the deformed field. We take mixed volume to be the coefficient of the product of separate scaling variables in ordinary lattice volume. One can apply the complex theorem over this Puiseux field by descending the finitely many coefficients to a finitely generated field over $`\mathbb Q`$ and embedding it into $`\mathbb C`$. Emptiness of each initial system, dimension and finite scheme length are unchanged by algebraically closed base extension.

See [the 1975 original](https://www.mathnet.ru/eng/faa2258) and the [English translation](https://doi.org/10.1007/BF01075595).

## 4. Computing the mixed volume by lifting

Each pair of permutations $`P,Q`$ with $`A=I+P+Q`$ nonsingular on $`H`$ gives exactly one candidate $`B`$ satisfying (3), and these are all the possibilities. In fact use the first column $`b`$ as reference, so the columns are $`b,Pb,Qb`$ with $`b=A^{-1}\lambda`$. The entries of $`b`$ are distinct by the exclusions, so the relative permutations are unique. The inverse exists on the full space since $`A`$ acts by 3 on the constant line. Conversely sorting $`b`$ determines $`P_1,P_2=P P_1,P_3=Q P_1`$ from (3). All these weights are rational.

Fix one such $`B`$. Substitute $`t_{ij}=s^{-B_{ij}}a_{ij}`$ with each $`a_{ij}`$ a unit of weight zero. Write $`a^0`$ for its constant coefficient. In column $`j`$ put the entries of $`a^0`$ in the order prescribed by $`P_j`$, and denote their prefix products by $`U_{kj}`$, with $`U_{0j}=1`$ and $`U_{nj}=q_j`$. For every interior $`k`$ exactly three terms win, one per column. The two leading equations are a rank-two linear system on the three $`U_{kj}`$, all two-column minors nonzero. Its kernel is a line with all three coordinates nonzero on its punctured part. Consequently
```math
 U_{kj}=\beta_{kj} x_k \qquad (1\le k<n),
```
with fixed nonzero $`\beta_{kj}`$, normalized by $`\beta_{k1}=1`$. Extend by $`x_0=x_n=1,\ \beta_{0j}=1,\ \beta_{nj}=q_j`$.

Dividing adjacent prefixes shows that the entries at rank $`k`$ in all three columns are fixed multiples of $`l_k=x_k/x_{k-1}`$. Here $`\prod l_k=1`$, and prefix products invert the change. The row products now prescribe a monomial map on the torus $`\prod l_i=1`$ with exponent action $`P_1+P_2+P_3`$ on its lattice of one-parameter subgroups $`H\cap\mathbb Z^n`$. Indeed row $`i`$ uses $`l_{P_j^{-1}(i)}`$ in column $`j`$. The constants on the right multiply to 1 because $`\prod p_i^0=\prod q_j`$. Smith normal form, or diagonalizing the map by integral changes of basis, gives exactly
```math
 |\det((P_1+P_2+P_3)|_H)|=|\det(I+P+Q)|/3
```
distinct simple preimages. The equality uses the unimodular factor $`P_1`$ and the action by 3 on the quotient by the sum-zero lattice, identified with $`\mathbb Z`$ by the coordinate sum. The leading system is simple also before elimination. Prefix products are torus coordinates after fixing the column products. The paired equations eliminate two coordinates at each rank by invertible linear systems, and the remaining $`n-1`$ independent row equations have invertible differential by the same lattice calculation.

Clear denominators of the weights by taking a common root of $`s`$, and divide each equation by its leading power. In the column-product coordinates the resulting equations (including $`n-1`$ row constraints) have coefficients in a formal power series ring and specialize to the system just solved. Each simple root lifts uniquely by the formal implicit function theorem, equivalently by solving for successive coefficients with the same invertible Jacobian. Uniqueness persists after any further ramification, so all Puiseux solutions are counted once. Their differentials remain invertible. Since every solution must have one of the weights above, summing the contributions yields
```math
 D(n,3)=\frac13\sum_{P,Q\in S_n}|\det(I+P+Q)|.
```
The singular pairs contribute zero. The identity pair alone gives a positive contribution. This computation also shows generic simplicity, since existence of a singular root is constructible and the same deformation rules it out.

## 5. Descent and the lower widths

Use the equivalent ordered coordinates $`g,h,u,v,y`$ subject to $`h_C u_R=g_R v_C`$. Permuting the four lists independently preserves this relation. Intersect the nonempty open of success with its translates by all these finite permutations and with the open where each list has distinct entries. This is still nonempty by irreducibility. Mapping to polynomial coefficients by the four edge factorizations and keeping $`y`$ covers the open with the three nonconstant corners nonzero and has finite fibers. Indeed each list is recovered up to order by factoring, and the only compatibility is the corner. The discarded closed subset has smaller dimension, so the closure of its image also has smaller dimension. This gives the asserted genericity in the original target. The edge-coordinate changes have invertible differential on each ordering. Differentiating a product of distinct linear factors and evaluating at each root detects each individual variation, and the edge scalars are known from the axes. Restricting to the common corner simply identifies the two copies of the same coordinate. Combined with the Laurent margin chart, this transfers simplicity to the coefficient equations. Distinct $`g,h`$ ensure one representative per relabeling orbit in a fixed axis ordering. The disjoint assignments multiply $`D(n,3)`$ by $`n!3!`$, as claimed.

Interchanging $`X,Y`$, exchanging $`g,h`$ and transposing $`w`$ identifies the two coefficient maps, interchanges the two site permutation groups and transposes the free block by a lattice isomorphism. It preserves the counts, simplicity and reduced mixed volume. Even for $`n=3`$ the ligand types remain distinguished.

For $`m=1`$ there are no interior equations and $`N(n,1)=n!`$. For $`m=2`$ the weight columns are $`b,-b`$. At a strict downward bend of the maximum of the two sorted prefix paths there are at most two terms. If the bend has just one term the corresponding initial equation is impossible. With two terms and $`k\ne n-k`$, pairing the ranks $`k,n-k`$ gives the same two-column independence obstruction as in Section 1. At $`k=n-k`$ the two strict maximizing sets in opposite columns are complementary and define the same monomial, with generically nonzero combined coefficient. Some strict downward bend must exist for a nonzero weight, since the maximum has endpoints zero and positive interior. In first-column coordinates with product fixed, the support polytope at rank $`k`$ is the convex hull of the size $`k`$ and size $`n-k`$ subset sums of the $`n`$ characters, using $`e_i`$ for standard basis vectors (the first $`n-1`$ exponent vectors are the standard basis and the last is $`-\sum_{i<n}e_i`$). This proves generic attainment for width two. Ren, Martini and Torres state $`N(n,2)=2(n!)^2`$ in Theorem 4.4, which would give reduced volume $`n!`$ after division by $`2n!`$. The width-three theorem is independent of that assertion.

## 6. Reproducible arithmetic and comparison

Run `python3 -B checks/check.py 7` and `python3 -B checks/independent.py`. Both are standard-library checks, supplementary to the proof. The first groups the first permutation by conjugacy, using simultaneous conjugation invariance and class size $`n!/\prod_l l^{a_l}a_l!`$ for $`a_l`$ cycles of length $`l`$ (cycles up to rotation and equal-length cycle order). It uses the transposed matrices and integer fraction-free elimination. The second checks through $`n=6`$ with no conjugacy grouping, using the determinant expansion. For fixed $`P`$ it accumulates the signed choices of identity, $`P`$ or $`Q`$ in each row by the partial values required of $`Q`$, then evaluates for every $`Q`$. The resulting values are

| $`n`$ | $`D(n,3)`$ | $`N(n,3)`$ |
|---:|---:|---:|
|1|1|6|
|2|6|72|
|3|54|1,944|
|4|1,128|162,432|
|5|34,200|24,624,000|
|6|1,315,440|5,682,700,800|
|7|79,737,840|2,411,272,281,600|

In §5 Ren, Martini and Torres fix an ordering of both lists of single-site constants. Figure 8 therefore concerns the $`3n`$ equations with both indices positive in the $`3n`$ interactions, before the margin reduction. For generic data their isolated torus count is $`N(n,3)`$, so their mixed volume is at least $`N(n,3)`$ by Bernstein's bound. At row 3, column 6 the figure prints $`1{,}349{,}713{,}408`$, below the required $`5{,}682{,}700{,}800`$. The entries involving 3 and a second size from 1 through 5 all agree with $`N`$. We draw no conclusion about the cause of the discrepancy.

## 7. The original and reduced mixed volumes

For all positive sizes the mixed volume in the original interaction variables with axes fixed is exactly $`n!m!`$ times the reduced mixed volume. The referee for the [four-by-three page](../four-by-three-binding-sites/README.md) gave this factorization for $`n,m\ge2`$ and reported a matching gfan calculation at $`(6,3)`$. We include a justification so the comparison uses no external numerical output.

Use the integral torus chart consisting of $`r_i`$, $`c_j`$ for $`j<m`$, and the free interaction block. Its inverse has integer exponents by successive division. With arbitrary generic coefficients in the original supports, the edge equations depend only on the margins. They have exactly $`n!m!`$ simple margin solutions. Indeed the $`n`$ equations for row products have degrees $`1,\ldots,n`$ and at most $`n!`$ isolated solutions by Bézout. For fixed such products the other $`m-1`$ equations, in all $`m`$ column products with their product prescribed, have degrees $`1,\ldots,m-1,m`$ and at most $`m!`$ isolated solutions. The specialized elementary symmetric equations attain both bounds with simple roots by generic factorization, so by persistence the generic bounds are attained (the corner sets the common product). More explicitly the row system is generically finite by the invertible differential at a simple specialization, and the same holds for the combined margin system. These assertions use the incidence graph with each equation's independent constant treated as its output. Hence the Bézout bounds on isolated points apply to the whole generic fiber.

For each of these finitely many margin solutions, evaluation of the independently chosen interior coefficients maps onto the reduced coefficient space. Every projected monomial has at least one original term with a nonzero margin multiplier, and different projected monomials use disjoint coefficients. Thus all fibers simultaneously have generic reduced counts by Bernstein. One may take the interior coefficients algebraically independent over the edge data and its algebraic closure. The triangular Jacobian gives simplicity and the unimodular chart preserves counts. Bernstein applied to the whole generic unrestricted system gives the claimed product of mixed volumes. This argument concerns independent coefficients on fixed supports. Attainment for the binding coefficients needs a separate argument, as [Part II](strict-loss.md) demonstrates.
