SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here.*

# Referee report on the width-three count

**I accept the main theorem of [proof.md](../proof.md), lines 3–7.** I found no missing solutions, extra permutation factor, or unproved genericity assumption in the argument for any $`n\ge1`$. The deformation does two different jobs. It excludes all proper face roots for the constrained coefficients and it enumerates the roots of the full reduced system by simple lifts. Both arguments work. The most important fix concerns the separate width-two paragraph and its external justification.

There are three counts. Here $`P,Q`$ range independently over all permutation matrices of size $`n`$.

| What is fixed | Generic number of simple solutions |
|---|---:|
| Ordered axes and one assignment of both opposite edges | $`D=\frac13\sum_{P,Q}\lvert\det(I+P+Q)\rvert`$, the reduced mixed volume |
| Ordered axes, allowing all opposite-edge assignments, equivalently site orbits | $`N=6n!D=2n!\sum_{P,Q}\lvert\det(I+P+Q)\rvert`$ |
| All site constants and interactions labelled and unknown | $`6n!N`$ |

The middle row is the comparison for [RMT, Figure 8](https://arxiv.org/pdf/1711.06865#page=14). Its first five relevant entries agree. **The last entry is too small even as an upper bound.** This conclusion needs no equality between the original and reduced mixed volumes. The independent tests below use actual equations and convex geometry.

## Findings in descending order of seriousness

Line references are to [proof.md](../proof.md). Quoted passages below are proposed replacement text.

### 1. Width two needs a more reliable justification for the numerical degree — local, substantive

Line 100 correctly excludes proper faces, then imports the number from [Ren, Martini and Torres, Theorem 4.4](https://link.springer.com/article/10.1007/s00285-018-1295-x). The theorem statement gives precisely the quoted number. Its proof infers convergence of a path from convergence of its image and polynomiality of the map. That implication is false, even at some simple finite fibers. It also occurs on [arXiv p. 12](https://arxiv.org/pdf/1711.06865#page=12). Moreover in [Proposition 4.3, pp. 10–11](https://arxiv.org/pdf/1711.06865#page=10), $`(a_i-\mu_i)\mu_n=\mu_{n-i}`$ calls for a plus sign in $`a_i`$, and the plus-sign last coordinate $`\mu_n+1/\mu_n`$ has zero derivative at $`1`$. The asserted invertibility there cannot justify dominance for that map. These issues affect reliance on the citation. The width-three proof uses neither step.

**Exact replacement for the last sentence of line 100**, if keeping the submission within its present proof.

> This proves generic attainment for width two. Ren, Martini and Torres state $`N(n,2)=2(n!)^2`$ in Theorem 4.4, which would give reduced volume $`n!`$ after division by $`2n!`$. The width-three theorem is independent of that assertion.

To retain an unconditional derivation of the numerical value, use the full replacement block in the working file EXTENSION.md, §1 instead. That argument is marked unreviewed.

### 2. Identify the system in the Figure 8 comparison — important clarification

Line 116 is correct under the convention of [RMT §5, p. 12](https://arxiv.org/pdf/1711.06865#page=12). The word “original” could also suggest keeping $`g,h`$ as variables. The fully labelled system has $`6n!`$ orderings per orbit. Replace the paragraph with the following.

> In §5 Ren, Martini and Torres fix an ordering of both lists of single-site constants. Figure 8 therefore concerns the $`3n`$ equations with both indices positive in the $`3n`$ interactions, before the margin reduction. For generic data their isolated torus count is $`N(n,3)`$, so their mixed volume is at least $`N(n,3)`$ by Bernstein's bound. At row 3, column 6 the figure prints $`1{,}349{,}713{,}408`$, below the required $`5{,}682{,}700{,}800`$. The entries involving 3 and a second size from 1 through 5 all agree with $`N`$. We draw no conclusion about the cause of the discrepancy.

### 3. Make the generic quantifier explicit — expository

The logic in line 57 is sufficient when “generic” is read separately for each fixed condition. Avoid suggesting that one complex start works for every conceivable open over $`\mathbb C`$. Replace the passage beginning “The deformation tests generic statements” through the end of that paragraph with the following.

> For each fixed constructible condition on the irreducible ordered target, either it or its complement contains a nonempty open. Inside that open choose a nonempty principal open. At any start in this principal open its defining regular function on the deformed parameters is a Laurent polynomial in $`s`$ nonzero at $`1`$, hence nonzero in the Puiseux field. Constructible descriptions of existence of torus roots, including singular roots, remain valid over algebraically closed extensions by quantifier elimination. Thus for generic starts each such condition at the deformed point has its generic truth value. We need only finitely many conditions, since there are finitely many tuples of initial supports.

### 4. Correct the Bernstein locator and spell out the sign convention — minor

Line 72 cites “Theorems 1 and 2”. The [1975 original, p. 2, full text via MathNet](https://www.mathnet.ru/eng/faa2258) labels the relevant statements A and B(a). See also [Euclidean Distance Degree and Mixed Volume, §4, Proposition 1](https://link.springer.com/article/10.1007/s10208-021-09534-8). Replace the first sentence of line 72.

> By Bernstein's Theorems A and B(a) in the 1975 original, absence of common torus zeros for all nonzero initial weights implies that all torus roots are isolated and their total multiplicity equals the mixed volume. Negating the weights converts our maxima to minima. This applies both generically and, by the field argument below, over the deformed field.

### 5. State the transposition and remove an ambiguity in width two — minor

Append to line 98.

> Interchanging $`X,Y`$, exchanging $`g,h`$ and transposing $`w`$ identifies the two coefficient maps, interchanges the two site permutation groups and transposes the free block by a lattice isomorphism. It preserves the counts, simplicity and reduced mixed volume. Even for $`n=3`$ the ligand types remain distinguished.

In line 100 replace the parenthesis about the last character with “(the first $`n-1`$ exponent vectors are the standard basis and the last is $`-\sum_{i<n}e_i`$)”, using $`e_i`$ here for standard basis vectors.

## Detailed checks of the proof

### Reduction and paired equations, lines 13–39

**Pass — model, dimensions, edges.** I expanded the microstate products using [RMT Definitions 2.4–2.5](https://arxiv.org/pdf/1711.06865#page=4) and checked the interpretation against [System (2)](https://arxiv.org/pdf/1711.06865#page=6) and the axes. The intended interaction product uses $`i\in I,j\in J`$, including empty subsets, despite switched index labels and missing axis terms in the typeset general display. The far corner is the product of all parameters, so its nonvanishing excludes solutions outside the torus. For $`b=m`$ and $`a=n`$ the two edge coefficient lists are the elementary symmetric functions of $`u`$ and $`v`$ times $`h_C`$ and $`g_R`$. Their top terms agree exactly when $`\prod r_i=\prod c_j`$. Dropping $`c_m`$ gives independent torus parameters. Including the interior gives $`2n+2m-1+(n-1)(m-1)=nm+n+m`$, the target dimension.

**Pass — integral chart and strict positivity.** Set $`x_{ij}=w_{ij}`$ for $`i<n,j<m`$. The other entries in those rows are $`r_i/\prod_{j<m}x_{ij}`$, and the other entries in those columns are $`c_j/\prod_{i<n}x_{ij}`$. Use the last row product to obtain the corner, where the last column then agrees. Both maps are Laurent monomials in the free entries and margins. There is no finite covering index. Weights complete integrally by zero margins. Each interior rectangle sum averages to zero at a fixed size. If all vanish, swapping a single row shows that all $`b`$-subset sums in any row difference vanish. Swapping a column makes the difference constant, and $`b>0`$ makes it zero. The swaps exist because $`a<n,b<m`$. Equal rows and zero column sums force zero. Thus every nonzero weight has strictly positive maximum at each interior size and discards the target.

**Pass — (1), including $`2k=n`$.** In $`r_I c_J`$ the overlap is counted twice. Dividing the product of the whole matrix by $`r_I c_J`$ and restoring one copy of $`w_{I,J}`$ gives $`w_{I^c,J^c}`$. Multiplying by $`g_Rh_C/(g_Ih_J)`$ gives exactly $`K d_I e_J g_Ih_Jw_{I,J}`$. Complementation bijects the terms of $`(k,1)`$ with those of $`(n-k,2)`$. When $`2k=n`$ the second indices are still 1 and 2, so these are two different equations. As $`k`$ runs from 1 to $`n-1`$ each interior equation appears exactly once.

**Pass — all two-column minors.** Up to sign the minor for $`(I,j),(I',j')`$ is $`h_jh_{j'}(d_I e_j-d_{I'}e_{j'})`$. At fixed compatible margins a differing row contributes a distinguishing power of $`g_i`$, or a differing column one of $`h_j`$. These variables are free. This works even for two different sets in the same column and for two columns using the same set. Reduction may rescale each term column by a nonzero scalar, preserving rank. The deformation keeps the displayed columns constant, which is crucial when taking leading terms.

**Pass — (2) and $`n=1`$.** Each row contains three copies of $`g_i`$, so $`p_i=g_i^3r_i=g_i/d_i`$. Each column contains every $`g_i`$ once, so $`q_j=g_Rc_j`$. Both total products equal $`g_R^3\prod_i r_i`$. For a single row, $`w_{1j}=c_j`$ and the row condition is automatic. The empty mixed volume is 1, and the sole determinant is 3, giving six orbits.

### Three lists, lines 43–47

**Pass — ties and the direction of the inequalities.** I tested the statement with winners counted as indexed subsets. At a strict bend where $`F_j(k)=M(k)`$,
```math
2F_j(k)-F_j(k-1)-F_j(k+1)
\ \ge\ 2M(k)-M(k-1)-M(k+1)>0.
```
This is precisely the gap between sorted entries $`k`$ and $`k+1`$. Even ties within the first $`k`$ now give only one maximizing subset. Thus three winners require all three columns **at a strict bend**. Away from a bend that inference would fail. For example, $`(1,1,-2),(1,0,-1),(0,0,0)`$ give exactly three rank-one winners from two columns but just one rank-two winner.

All three paths agree at 0 and $`n`$ by the column sums. Between successive strict bends or endpoints, the first differences of $`M`$ are nondecreasing on the interval, so $`M`$ is at most its chord. The concavity of each $`F_j`$ puts it at least at that chord, and $`F_j\le M`$. This includes adjacent bends, flat segments and the case of no strict bend. Taking differences gives identical sorted columns. A nonconstant sorted zero-sum column has strictly positive proper prefix sums by comparing the two block averages. This last fact applies even before the lemma when just one column is nonconstant.

### Puiseux argument and boundary, lines 51–72

**Pass — direction and parameter space.** All sums $`A`$ preserve $`H`$. A singular restriction has proper image there, and the image of a coordinate-tie hyperplane has dimension at most $`n-2`$. The finite union misses lattice points by the integer-grid argument in the basis $`e_i-e_n`$. For $`n=2`$ the tie subspace is just zero. The excluded sets are linear, so every nonzero multiple of $`\lambda`$ avoids them. Direct substitution preserves the total products, $`d,e,h,K,q`$ and both targets in (1). The exponent of $`s`$ in $`p_i/p_i^0`$ is $`-3\lambda_i+2\lambda_i=-\lambda_i`$.

**Pass — transfer in both directions.** The ordered space is irreducible. Root existence for each fixed face is a constructible projection after clearing invertible denominators. The same applies with a vanishing Jacobian determinant. A dense constructible set contains an open, and a nondense one is missed by an open. The principal-open test in finding 3 applies to either. Equivalently, if a bad condition held densely, one could start inside its open intersected with all required minor conditions, contradicting exclusion over the algebraically closed Puiseux field. Only parameter Laurent polynomials are evaluated at $`1`$. No evaluation or convergence of formal solutions is needed. A single arbitrary successful specialization alone would be insufficient.

**Pass — leading terms of the full equations.** With weight equal to negative order, the column sums of $`B`$ are zero, its row sums are $`\lambda`$, and some column is nonconstant. At each interior rank the positive maximum beats both constant targets. The two leading equations apply the same constant coefficient matrix to the vector of winning monomial leading coefficients, all nonzero. One column cannot annihilate a nonzero entry and any two columns are invertible together. The lemma now applies. Sorting gives (3), and the exclusions force an invertible restriction and no tied entries.

**Pass — proper initial systems, including very small retained sets.** First take the ordinary support face with $`L`$, ignoring any valuation of the coefficients. The margin chart still reconstructs a full matrix with (2). The paired faces agree term for term and have no right sides. Each retained set is nonempty. If just one or two terms survive at any rank, the paired equations already contradict the minors over the field. For larger retained sets take the maximum $`B`$-weight among them. Its sign is immaterial since the targets have already gone. One or two winners again contradict the leading equations.

For all remaining cases, choose a single positive $`\epsilon`$ so small that every strict comparison in $`L`$ survives the perturbation by $`\epsilon B`$ at every rank. There are finitely many comparisons. Existing ties are resolved exactly by $`B`$. The lemma only needs zero **column** sums, so the row sums $`\epsilon\lambda`$ cause no problem. Every possible sorting matrix sum representing $`\epsilon\lambda`$ is invertible on $`H`$. The largest inverse norm among this finite set bounds $`\|z_\epsilon\|/\epsilon`$ uniformly, even if permutations vary. The entries of $`L+\epsilon B`$ therefore tend to zero while the array tends to $`L`$. This rules out every nonzero $`L`$, including directions exposing faces of higher codimension.

**Pass — exact supports and Bernstein.** In the free block the paired support at rank $`k`$ is
```math
\{0\}\ \cup\
\left\{\left(({\bf1}_{i\in I}-{\bf1}_{n\in I})
({\bf1}_{j=l}-{\bf1}_{3=l})\right)_{i<n,\,j<3}
\ \middle|\ |I|=k,\ l\in\{1,2,3\}\right\}.
```
Here $`0`$ is present for nonzero targets. Both factors are nonzero at interior sizes. The three column vectors $`(1,0),(0,1),(-1,-1)`$ are pairwise nonparallel. In the same column equality would make two indicator vectors differ by a constant, necessarily zero at fixed size. There are $`3\binom nk+1`$ points, including the target, in each support. Complementing both factors reverses both signs. Thus no unnoticed aggregation changes a face. Strict positivity in every nonzero direction also places zero in the interior of each Newton polytope.

There are $`2(n-1)`$ equations and that many free coordinates. I checked the sufficient direction of [Bernstein's original face criterion](https://www.mathnet.ru/eng/faa2258), including isolation. It applies to these specific coefficients once the face test passes. The mixed volume is the coefficient of the product of separately labelled scale factors in volume with unit lattice cube of volume one. Even paired identical polytopes take separate factors. For Puiseux coefficients use the subfield generated over $`\mathbb Q`$ by the finitely many coefficients. Its algebraic closure embeds into both fields by choosing a transcendence basis and extending the embedding. Torus emptiness, dimension and finite vector-space length are invariant under these base extensions. No embedding of the whole Puiseux field over $`\mathbb C`$ is required.

### Enumeration, lattice and lifting, lines 76–94

**Pass — no missing or repeated weight.** The first column $`b`$ determines unique relative permutations $`P,Q`$ carrying it to the other two because all its entries are distinct. Conversely $`A=I+P+Q`$ maps the constant line by 3 and preserves $`H`$. For an invertible restriction, $`b=A^{-1}\lambda`$ belongs to $`H`$, is rational and has distinct entries. Sorting gives the unique triple $`P_1,PP_1,QP_1`$ taking ranks to row indices. This constructs the weight for every such pair. If two pairs gave the same array they would agree on each distinct entry of $`b`$. No quotient by conjugacy or permutation of the columns is taken in counting weights. Singular restrictions cannot occur by the choice of $`\lambda`$.

**Pass — leading equations and independent coordinates.** In a fixed column order, the $`n-1`$ free prefixes with endpoints $`1,q_j`$ give integral torus coordinates on the column-product fiber by adjacent division. At each rank the three winning subsets are the three strict prefixes. All maximal minors of the two by three coefficient matrix are nonzero. This both permits eliminating columns 2 and 3 and ensures the surviving kernel line meets the torus in a punctured line. The ranks use separate prefix variables. The remaining $`x_k`$ give $`l_k=x_k/x_{k-1}`$, with $`x_0=x_n=1`$, bijectively on $`\prod l_k=1`$.

**Pass — row dependence and the divisor 3.** Before imposing the leading pairs, one can vary column 1 by any product-one row multiplier vector, so the first $`n-1`$ row products are independent on the column fiber. The last follows from the total product. After solving the pairs put $`S=P_1+P_2+P_3`$ and
```math
C_i=\prod_{j=1}^3
\frac{\beta_{P_j^{-1}(i),j}}{\beta_{P_j^{-1}(i)-1,j}}.
```
Then row $`i`$ is $`\prod_k l_k^{S_{ik}}=p_i^0/C_i`$. The $`C_i`$ telescope in product to $`\prod_j q_j=\prod_i p_i^0`$, so the right side belongs to the product-one torus. On cocharacters use the exact sequence
```math
0\longrightarrow H_{\mathbb Z}\longrightarrow\mathbb Z^n
\xrightarrow{\ \sum\ }\mathbb Z\longrightarrow 0.
```
The quotient action is multiplication by 3. In the integral basis $`e_1-e_n,\ldots,e_{n-1}-e_n,e_n`$ the matrix is block triangular. Thus $`|\det S|=3|\det(S|_{H_{\mathbb Z}})|`$ and $`S=(I+P+Q)P_1`$. Splitting the integer lattice as the sum-zero lattice plus the constant integer line would generally have index $`n`$ and is unnecessary. Equivalently the prefix exponent matrix has columns $`S(e_k-e_{k+1})`$ with one row dropped. These adjacent differences are also an integral basis. Smith form gives surjectivity and exactly $`|\det(I+P+Q)|/3`$ preimages. The logarithmic differential is invertible in characteristic zero, proving independence even on the remaining $`n-1`$ variables. The identity pair contributes $`3^{n-1}`$, a useful normalization check.

**Pass — simplicity, existence and exhaustion.** There are $`3(n-1)`$ coordinates after fixing columns, $`2(n-1)`$ leading pair equations and $`n-1`$ row equations. The invertible linear eliminations followed by the invertible row differential give a square nonsingular Jacobian. For a common denominator $`d`$ of $`B`$, set $`s=\tau^d`$. Multiplying the rank equations by $`s^{M(k)}`$ after substitution leaves nonnegative integer powers of $`\tau`$ and kills the targets at $`\tau=0`$. The row equations scale exactly using $`\sum_jB_{ij}=\lambda_i`$. Laurent denominators are units at each residue point. The formal implicit function theorem applies, and the same uniqueness over any further common ramification prevents missed fractional branches. Each residue point gives one solution, which stays simple over the field. Roots of unity acting on series do not constitute a site identification. Column and row elimination then gives simplicity in the reduced block. Exhaustion follows from the earlier necessary weight classification. Bernstein equates the resulting sum to the volume and the generic complex length. Constructibility of singular-root existence gives simplicity on a nonempty complex open.

### Descent, exchange and smaller widths, lines 98–100

**Pass — simultaneous genericity.** In coordinates $`g,h,u,v,y`$ the sole compatibility $`h_Cu_R=g_Rv_C`$ is invariant under independent permutations of the four lists. The intersection of the finitely many success opens and distinctness conditions is nonempty by irreducibility. Factoring recovers all lists up to permutation over the coefficient open with nonzero corners. The dimension computation above and finite fibers imply that the discarded proper closed subset cannot have dense image. Hence one generic polynomial works for every assignment at once.

**Pass — differential and orbit count.** For a list of distinct nonzero factors, evaluating the derivative of its product at each root detects the variation in that factor alone. First do this for the axes. Their variations and the variations in their products vanish in the kernel. Apply the same test to the opposite edges, whose scalars are now fixed. Shared corner equality removes exactly one coordinate on each side. In the Laurent margin chart only the reduced block remains, and its derivative is invertible. This checks the whole square coefficient Jacobian. With distinct axes, a site orbit has one representative in the chosen axis order and trivial stabilizer. Different assignments of $`u,v`$ have different margins and disjoint interaction fibers. There are $`n!3!`$ assignments. There is no additional division by $`3!`$ or by the number of rank orderings.

**Pass — exchange.** Transposing the matrix sends $`A_{ab}`$ to $`A_{ba}`$ after exchanging the two lists and variables. This is an isomorphism of labelled systems compatible with both group actions and a permutation of the free coordinates. It preserves multiplicity and lattice volume. It does not impose a new equivalence at $`(3,3)`$.

**Pass for width one and width-two attainment. Width-two numerical citation requires finding 1.** At width one there are $`n!`$ assignments and one point each. At width two, take $`x_i=w_{i1}`$ with $`\prod x_i=c_1`$. Then $`w_{i2}=r_i/x_i`$, so the two families of monomials are $`x_I`$ and $`x_{I^c}`$ up to scalars. This gives exactly the stated convex hull, since the target lies in it. A nonzero weight gives $`b,-b`$ with $`\sum b_i=0`$. The maximum prefix path has zero endpoints and positive interior. Without a strict downward bend it would lie below its zero chord. At such a bend there is at most one winning subset per column. A lone term cannot vanish. For $`2k\ne n`$ opposite-column terms cannot coincide as characters, since the two proper subset sizes differ and their indicator difference cannot be constant. Double complementation matches the two ranks and the two-column minor argument applies. For $`2k=n`$, the two winning sets are complementary. In the first-column representation their combined coefficient on $`x_I`$ is $`h_1g_I+h_2g_{I^c}r_{I^c}/c_1`$, generically nonzero simultaneously for all $`I`$. Treating this middle case as two independent equations would be wrong. The draft correctly merges it. The empty $`n=1`$ case needs no bend.

## Independent tests

Run the following from this directory with Bash, C++17 and Python 3.10 or later. The script caps virtual memory at 2,500,000 KiB per process, runs sequentially and uses local temporary files. It reads no code or certificates from the submission. The output of [the script](checks/rerun.sh) includes the inputs, histograms and totals.

~~~sh
bash checks/rerun.sh
~~~

### Actual polynomial fibers

[solve.cpp](checks/solve.cpp) builds the unpaired equations directly from all nonempty proper rectangles after solving the two sets of margins. It orders the axes once and loops over every permutation of each opposite list. Two reproducible samples use a fixed pseudorandom seed and split edge data. The third is the transpose of [RMT §5.1, p. 13](https://arxiv.org/pdf/1711.06865#page=13), at a prime where both opposite edges split. In all three cases the counts are geometric over $`\overline{\mathbb F}_p`$. Counting just rational points would test a different assertion.

| Target | Prime | Assignments solved | Simple roots per assignment | Total | Formula $`N`$ |
|---|---:|---:|---:|---:|---:|
| $`(2,3)`$ sample | 1,000,000,007 | 12 | 6 | 72 | 72 |
| $`(3,3)`$ sample | 1,000,000,007 | 36 | 54 | 1,944 | 1,944 |
| RMT $`(3,2)`$ transposed | 1,000,000,123 | 12 | 6 | 72 | 72 |

**Upper check.** Form a monomial set $`S_t`$ from sums of at most $`t`$ nonconstant exponents in the equations. Row reduce the relations from monomial multiples supported in $`S_t`$, prioritizing elimination of the outer layers. Take the unpivoted monomials in $`S_{t-1}`$ as a candidate spanning set. Require that it contain 1 and that multiplication of each member by every free variable **and its inverse** reduce into this set by the computed relations. Closure then proves spanning by induction on Laurent words. This gives a genuine upper bound on quotient dimension without a presumed degree or stabilization guess. At $`(2,3)`$ the depth was 3 with 37 columns and rank 31. At $`(3,3)`$ it was 5 with 2,581 columns and rank 2,515. The latter raw nullity is **66**, of which 12 are outer free columns. The closed inner span has size 54. Simply using the truncated nullity would miscount.

**Lower and simplicity checks.** The solver uses powers of $`z=w_{11}`$ in that span to produce a monic polynomial $`f`$ and polynomials for every free coordinate and inverse. [verify.py](checks/verify.py) checks primality, distinct lists, compatibility, completeness of the assignment grid and that the same coefficient array is used throughout each target. It checks $`\gcd(f,f')=1`$, $`w_{11}=z`$, inverse identities, all margins, every original rectangle sum including the edges and the constant, and coprimality of the reduced logarithmic Jacobian determinant with $`f`$. All substitutions are exact modulo $`f`$. Thus each root gives a different simple solution. Their number reaches the spanning bound. The transposed paper coefficients are explicitly asserted. The [sample data](checks/solutions.txt) and [paper data](checks/paper_solutions.txt) were reproduced byte for byte on rerun. Each line gives $`n`$, depth, column count, rank, degree $`d`$, then $`g,h,u,v,y`$, then the $`d`$ coefficients of $`z^d\bmod f`$ followed by $`d`$ coefficients each for a free coordinate and its inverse in row-major order, all in ascending powers.

### Mixed volumes from the reduced supports

[volume.cpp](checks/volume.cpp) constructs the exponents of all interior rectangles by the four entries of the completed weight for each free coordinate. It checks equality of the two supports in each pair, distinctness and zero sum of the nonconstant exponents. Their average permits dropping the target for the convex hull. No constraints on orders of columns, solutions of the polynomial system, determinants of sums of permutations or data from the earlier certificate enter this computation.

I used a regular subdivision with separate integer heights on the points of each **distinct** polytope. For a fine subdivision, a full cell is the sum of simplices whose direction spaces are independent. This follows by taking common lower faces of the lifted summands. Generic heights prevent dependent tie equations from holding simultaneously. The projected lower faces tile the Minkowski sum and still do so after positive rescaling of the summands. The power of each scale in a cell volume is the dimension of its simplex. Each polytope is repeated twice, so only sums of triangles contribute to the desired coefficient.

For each tuple of triples, solve the equal-height equations for a common slope. Discard rank-deficient tuples and test every other point against the supporting planes for full-rank tuples. All accepted tuples were strict away from the selected points. Thus even if the integer heights have degeneracies elsewhere, a sufficiently small generic perturbation preserves this list. Every independent tuple has a continuously varying unique slope and is either strictly accepted or violates some inequality strictly. The list is finite. With $`r=n-1`$ triangles and edge matrix $`E`$, cell volume contributes
```math
|\det E|\,\prod_{k=1}^r (t_k+t'_k)^2/2^r.
```
The desired square-free coefficient is $`|\det E|`$. The code uses integer fraction-free elimination with exact-division assertions, scaled normals and signed overflow trapping. Edge entries have magnitude at most 2 and height differences less than $`10^7`$. In dimension at most six the ordinary minors are bounded by $`5^6`$ by Hadamard and minors using the height column by $`6\cdot 10^7\cdot 5^5`$ by expansion. The elimination products and back substitution fit signed 64-bit arithmetic.

| Size | Points per distinct polytope excluding 0 | Triple tuples per run | Full rank | Accepted cells at seeds 17813 and 47071 | Volume in both runs |
|---|---|---:|---:|---:|---:|
| $`(3,3)`$ | 9, 9 | 7,056 | 3,414 | 18 and 18 | **54** |
| $`(4,3)`$ | 12, 18, 12 | 39,494,400 | 24,601,248 | 439 and 411 | **1,128** |

These equal the proposed $`D`$ values. Applying the independently checked assignment factors gives 1,944 and 162,432.

### Brute force on three lists

[lists.py](checks/lists.py) enumerates all indexed subsets for each individual column and rank, including the endpoints. It records the maximum and its multiplicity, then sums the multiplicities of attaining columns. Sorting is used for the comparison with the conclusion. The test asserts both directions, including all-zero columns.

| Enumeration | Integer range and sizes | Arrays or representatives | Passing the hypothesis | Counterexamples |
|---|---|---:|---:|---:|
| All ordered arrays with zero column sums | $`[-2,2]`$ for $`1\le n\le4`$, $`[-1,1]`$ for $`n=5,6`$ | 3,556,982 | 820,676 | 0 |
| Up to reordering each column independently and exchanging columns | $`[-3,3]`$ for $`2\le n\le10`$ | 9,237,974 | 930 | 0 |

The first pass examined all interior ranks even after a failure. It saw 177,624 array-rank instances of exactly three winners from two columns and 115,560 from just one column. None gave a counterexample across all ranks. In the second pass the symmetries preserve both the hypothesis and the conclusion. The two ranges overlap.

### Lattice and arithmetic cross-check

Separately, [lattice.py](checks/lattice.py) constructs row exponents directly by adding the numerator and denominator contributions of each prefix variable in rank order. It evaluates determinants by signed subset recursion. It checks the factor 3 against the full matrix through $`n=7`$, including singular cases, and every choice of the omitted row through $`n=5`$. It groups one relative permutation by cycle type, counting weights by enumerating actual permutations, and tries every other relative permutation. This is an arithmetic consistency check only. It reproduces all of lines 108–114, including $`D(7,3)=79{,}737{,}840`$. I read both draft algorithms. Simultaneous conjugation preserves the determinant and transposition preserves it as well. The partial-permutation expansion in the second script retains multiplicities when two or three labels select the same entry.

## Comparison with the paper

**Pass for the submission's claim of a discrepancy.** I inspected the rendered [arXiv Figure 8 on p. 14](https://arxiv.org/pdf/1711.06865#page=14), its surrounding text and [Question 6.1 on p. 15](https://arxiv.org/pdf/1711.06865#page=15). I also checked the [published Figure 8](https://media.springernature.com/lw685/springer-static/image/art%3A10.1007%2Fs00285-018-1295-x/MediaObjects/285_2018_1295_Fig8_HTML.png). The table is upper triangular. Here are all its printed cells with either index 3, in the actual row and column order.

| Row, column | Printed mixed volume | Reduced $`D`$ | $`6n!D`$ | Comparison |
|---|---:|---:|---:|---|
| 1, 3 | 6 | 1 | 6 | equal |
| 2, 3 | 72 | 6 | 72 | equal |
| 3, 3 | 1,944 | 54 | 1,944 | equal |
| 3, 4 | 162,432 | 1,128 | 162,432 | equal |
| 3, 5 | 24,624,000 | 34,200 | 24,624,000 | equal |
| 3, 6 | 1,349,713,408 | 1,315,440 | 5,682,700,800 | short by 4,332,987,392 |

The normalization follows from [the opening of §5](https://arxiv.org/pdf/1711.06865#page=12) and the six interactions in [§5.1](https://arxiv.org/pdf/1711.06865#page=13). The figure reports mixed volumes. Attainment for the constrained coefficients needs a separate proof. In particular the 156,966 numerical roots mentioned in [§5.4](https://arxiv.org/pdf/1711.06865#page=15) are a separate, incomplete computation. The lower bound at $`(6,3)`$ follows from the generic count and Bernstein's upper bound on isolated torus roots with the axes fixed. This is stronger than a divisibility suspicion. The simple residue modulo $`2^{32}`$ of the proposed count is 1,387,733,504, different from the printed entry. I infer no particular software failure.

## Scope and unchecked items

* I did not recompute the original high-dimensional volumes with gfan or diagnose its run. The extra argument about the original supports in the working file EXTENSION.md is unreviewed and unnecessary for the stated inequality.
* I solved the finite-field instances listed above. I did not enumerate complex roots numerically, run a direct polynomial solve at $`n\ge4`$, or independently enumerate reduced mixed cells at $`n\ge5`$. The finite-field instances test the argument and do not by themselves establish a generic characteristic-zero theorem.
* I did not re-referee the earlier computer-assisted proof or run its Lean files, search scripts, or certificates. I read the two draft arithmetic scripts and used a separate implementation for the table. No claim about prior discovery or completeness of the searches in PRIOR_WORK.md is assessed.
* I used the standard field, constructibility, implicit function, lattice and Bernstein theorems as mathematical inputs. I checked the hypotheses here and the cited root-count criterion, without formally verifying these theorems or the code.
* There is no audit of real positivity, nongeneric targets, the general problem with both widths at least four, or the rest of the RMT paper. No edits were made to the submission.
