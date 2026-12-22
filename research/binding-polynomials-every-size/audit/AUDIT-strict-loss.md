SOUND

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here.*

# Referee report on Part II

I accept the strict inequality for every $`n=5L`$, $`m=5H`$ with $`L,H\ge48`$. I found no mathematical defect that requires changing the proof or the range. The edits below clarify the quantifiers, the source attribution and two conventions.

For a generic polynomial with constant term 1, **each** assignment after fixing the two axis orders has at most $`M(n,m)-1`$ solutions. Here $`M(n,m)`$ uses the full reduced supports. There are $`n!m!`$ assignments. All these generic solutions are simple. In particular the claimed loss holds both for distinct orbits and with algebraic multiplicity. The proof gives an upper bound, leaving the exact generic degree undetermined.

I used [Part II](../strict-loss.md) as the submission, [Part I](../proof.md) for the model, chart, normalization, descent and comparison, and the working file RESULT.md for the statement of scope. Line references below refer to the draft copies. The two toy tests and a separate possible improvement are in the working file EXTENSION.md, **unreviewed**. No conclusion here depends on them.

## Findings in order of seriousness

There are no fatal or major findings. These are suggested replacements. None changes the theorem.

1. **Scope of genericity, minor.** Part II lines 11–18 start with generic ordered edge data. A reader quoting the two bullets alone could wrongly extrapolate from one exceptional edge specialization. Replace line 18 with

   > For fixed ordered edges satisfying these hypotheses, every interior target with finite simple fiber has strictly fewer torus roots than the full reduced mixed volume. If the hypotheses hold on a nonempty Zariski open set of ordered edges, the generic polynomial satisfies the strict bound after summing over assignments. The translate may depend on the edges.

2. **Identification of the question, minor.** The paper asks for counts. Its explicit conjecture in Question 6.1 concerns $`(4,3)`$. Part I line 3 could be read as attributing a universal conjecture to the authors. Replace its first sentence with

   > Equality with the mixed-volume bound fails in general. Ren, Martini and Torres ask for the count in Question 6.1 and discuss mixed-volume equality conditionally. Their explicit conjecture there concerns $`(4,3)`$.

   Replace the first sentence of Part I line 13 with

   > We use the cross-interaction model of Definitions 2.4–2.5 and §5.1 of [Ren, Martini and Torres](https://arxiv.org/pdf/1711.06865#page=4), including empty subsets for the axes and taking the interaction product over $`i\in I`$, $`j\in J`$.

3. **Choice of a difference, expository.** The hypothesis in Part II line 16 asks for vectors in spans. Lines 105 and 117 legitimately use alternating sums. For readers wanting individual ratios, append to line 34

   > In fact one may choose actual differences. Expand a nonzero maximal minor of the chosen rows multilinearly in their expressions as combinations of within-factor differences. Some summand has nonzero determinant and uses one such difference from each equation.

4. **Orientation in rectangles, expository.** Replace “The maximum at saturation is $`Ha`$” in Part II line 138 with

   > For $`(a,5H-b')`$ satisfying (5) the maximum of $`M`$ is $`Ha`$. For the double complement $`(5L-a,b')`$ it is $`Lb'`$. The maximizing rectangles correspond by complementation, with the same exponent differences.

5. **Meaning of a zero, terminology.** Replace the last sentence of Part II line 84 with

   > We call the ordinary negative cycle positions internal zeros because $`M_{ij}=0`$ there. At these positions $`W_{ij}=-1`$ and $`w_{ij}\ne0`$.

## Model, full supports and descent — pass

**What the paper says.** [Question 6.1, p. 15](https://arxiv.org/pdf/1711.06865#page=15) asks “What is the number of solutions for $`(n_1,n_2)`$?” It conditionally uses mixed-volume equality to discuss patterns and gives the specific conjecture 162432 for $`(4,3)`$. [Section 5 and Figure 8](https://arxiv.org/pdf/1711.06865#page=12) fix the axis factors to remove relabeling and discuss the original system. The paper gives no universal statement in the reduced coordinates. The strict-loss result answers the attainment issue and supplies no general counting formula. This is a fair application to the question with the qualification above.

I checked [Definitions 2.4–2.5](https://arxiv.org/pdf/1711.06865#page=4), the constant-term statement on p. 5 and [the worked equations](https://arxiv.org/pdf/1711.06865#page=13). The printed display starts the degree indices at 1 and crosses the index lists in its interaction product. The intended empty-subset and cross-pair conventions follow from the model, axes and example. The beginning of [the earlier proof](../../four-by-three-binding-sites/README.md) also flags this. No inference uses a claim about convergence of solution paths in the paper.

**Part I §1, lines 17–33.** Factoring the axes recovers $`g,h`$. On the two far edges one obtains $`h_C\prod(1+g_i r_iX)`$ and $`g_R\prod(1+h_j c_jY)`$. The single overlapping corner imposes $`r_R=c_C`$. It excludes zero site or interaction parameters when nonzero. Given compatible margins and free entries $`x_{ij}`$ for $`i<n,j<m`$, divide each of the first $`n-1`$ row and $`m-1`$ column products by its free product to fill the missing entries, then use either remaining margin at the corner. This is a torus isomorphism. Including the independent margins gives an invertible integral monomial change, with no lattice index.

In particular the rectangle exponent in the free coordinates is

```math
E(I,J)_{ij}=(1_I(i)-1_I(n))(1_J(j)-1_J(m)).
```

It is nonzero for every interior rectangle. Double complementation leaves it fixed. Direct multiplication gives $`w_{I^c,J^c}=r_R w_{I,J}/(r_I c_J)`$, so the pairing in Part I is valid even for unequal sizes. No width-three independence condition is needed.

**Part II §1 line 11 and Part I lines 27, 78.** For each interior size the mean rectangle weight is zero. If all weights vanish, swapping one row shows that every $`b`$-sum of a row difference vanishes. Column swaps make that difference constant and the sums make it zero. Zero column margins then force the whole weight to vanish. Every nonzero functional therefore has positive maximum and negative minimum. Separation puts 0 strictly inside each full-dimensional hull.

The support for each equation is $`\{0\}\cup\{E(I,J): |I|=a,|J|=b\}`$, taking the set of distinct exponents. Grouped coefficients are sums of axis monomials times margin units. At positive compatible edge parameters all summands are positive. Thus every grouped coefficient survives simultaneously on a nonempty open, including in the potentially repeated middle size. The constant is generically nonzero. The mixed volume is the coefficient of the product of all scaling parameters in volume with lattice cube of volume 1. No face truncation, restriction to the translate, division by a symmetry order or change to the lattice generated by the face differences occurs in this volume.

**Part I §5 line 104, Part II lines 26–32, 131.** The ordered edge torus is irreducible by solving for one margin. With free interior targets its dimension is $`2(n+m)-1+(n-1)(m-1)=nm+n+m`$. In $`(g,h,u,v)`$ the relation is $`h_C u_R=g_R v_C`$. All four lists can be permuted independently. Factoring over the open with nonzero nonconstant corners recovers them up to finitely many orderings. The map there is finite, also seen from monic equations for the factors with invertible products. At distinct factors its differential is invertible by evaluation at each simple root, followed by removal of the duplicated corner coordinate. The discarded closed sets have images of smaller dimension. Intersecting finitely many translates of a good open on this irreducible space therefore works simultaneously over a generic original target.

With one fixed ordering of $`g,h`$, distinctness gives exactly one representative of each site orbit. The $`u,v`$ orderings give disjoint assignments since each array determines its margins. This accounts for $`n!m!`$ even in a square. Exchanging the ligand types is outside the site action.

**Part I §7 lines 130–134, additional check for the comparison to Figure 8.** I also checked the bridge to the original mixed volume. In the unimodular coordinates above, the unrestricted edge supports give $`n`$ equations of degrees 1 through $`n`$ in the row products, including the corner. The other $`m-1`$ equations have degrees 1 through $`m-1`$ in the column products, with their product fixed by the corner. The latter product constraint has degree $`m`$. The elementary symmetric specialization has $`n!`$ and $`m!`$ simple nonzero solutions respectively, with the common product nonzero. Persistence gives the lower counts near this specialization. Generic finiteness follows from the simple specialization and the irreducible incidence graph with the independent constants solved for. Bézout gives the matching upper counts on the generic finite fibers. For each of those finitely many margins, independent interior coefficients surject onto the reduced coefficient space by grouping disjoint sets of original terms with nonzero multipliers. Genericity holds simultaneously by finite intersection, or by taking those coefficients transcendental over the algebraic edge solutions. The triangular system then has $`n!m!`$ times the generic unrestricted reduced count. Bernstein's generic equality gives the product of mixed volumes. This comparison is separate from proving strict loss for the dependent coefficients.

## Part II §1 — pass on the sufficient test

**Generic finiteness and simplicity.** I checked the differential before doing any boundary count. With axes fixed, differentiating at $`w=1`$ in entry $`ij`$ selects exactly the terms containing its two sites. This gives the tensor of the two displayed univariate polynomials. Evaluating the row polynomials at $`-1/g_s`$ produces a nonsingular diagonal matrix, and the column test at $`-1/h_t`$ does the same. The $`nm`$ tensors are a basis. Including the axes gives a block triangular Jacobian with invertible diagonal blocks. The all-ones example only witnesses dominance and a nonzero determinant.

The critical locus thus has smaller dimension, as does the closure of its image. Off that closure every preimage is simple and isolated, hence the algebraic fiber is finite. Dominance in equal dimensions also gives a constant generic degree. For instance the coordinate ring extension becomes finite after clearing the denominators of monic equations for generators over the function field, then free after a further localization by clearing denominators in a field basis. This avoids assuming the original map is proper. In the ordered margin chart the edge outputs depend only on the axes and margins, with invertible differential there. Invertibility of the full Jacobian transfers to the interior block. These arguments apply to the actual constrained family.

**Incidence and dependent coefficients, lines 13–20.** Freeze an admissible edge tuple, the translate $`T=t_0S`$ and all canceled forms. Write $`q`$ for the number of remaining factors and $`A`$ for the product of their affine dual vector spaces. At $`t_0`$, pull back each pair of face coordinates divided by their respective values and subtract. The value is zero and the derivative on $`S`$ is the character difference, without a coefficient multiplier. Rational independence stays independence over $`\mathbb C`$. Hence one can arrange a rank-$`q`$ Jacobian in the torus variables. Fixing any excess local variables, the implicit function theorem supplies a Euclidean open set in the **whole** space $`A`$ of forms.

The incidence in $`X\times A`$, $`X=\overline{\Phi(T)}`$, is closed by multihomogeneity, including zero forms. Its projection to $`A`$ is Zariski closed by [projectivity and properness](https://stacks.math.columbia.edu/tag/01WC). A polynomial vanishing on the Euclidean open in $`A`$ is zero. The projection is all of $`A`$. In particular the dependent tuple is included even if its entire parameter family lies outside the local open. Every canceled hyperplane contains $`X`$ by Zariski closedness. Neither transversality for the prescribed forms nor a preimage in $`T`$ is required. This argument is pointwise in the frozen edges. Genericity of those edges must come from the construction in §3.

**Lifting the closure point, line 22.** The torus image is constructible and contains a dense open of its irreducible closure, Euclidean dense over $`\mathbb C`$. Equivalently, in projective ratio charts with all coordinates nonzero it is a translate of a monomial torus image, closed there by integral diagonalization. Choose $`t_j\in T`$ tending in image to the required point. For fixed $`j`$, scale by $`R^W`$ and divide each projective vector by $`R`$ to the power of its own maximum. The nonmaximal entries tend to zero, including the constant, since every maximum is positive. Choose $`R_j>j`$ so the distance to the embedded face vector at $`t_j`$ is below $`1/j`$ in a product projective metric. This order of choices avoids any uniformity assumption on $`t_j`$. All scaled points $`p_j`$ have the same margins. They may leave $`T`$. The full projective image of any compact subset of the margin fiber is compact and avoids the constant-zero hyperplanes. Thus $`p_j`$ eventually leaves every such compact.

**An actual extra simple root, line 24.** In factor $`i`$ choose coordinate $`k`$ nonzero at the limit. For the full coordinate list $`v_i`$ and original linear form $`F_i`$ the correction is

```math
\Delta c_{ik}=-F_i(v_i(p_j))/v_{ik}(p_j)\longrightarrow0.
```

The convergence is in a single valid affine chart for all late $`j`$. This makes $`p_j`$ an exact solution. Repeated exponent coordinates differ by fixed nonzero margin factors and regroup by a continuous linear map. No new exponent has been added. On the affine space of forms vanishing at this fixed $`p_j`$, the same normalized differences using **all** coordinates give every cotangent vector, by full affine dimension in each factor. Independent choices in the factors make the determinant a nonzero polynomial on the product of those spaces. A further change of norm below $`1/j`$ inside it suffices to make $`p_j`$ simple. No uniform lower bound for that determinant is needed.

**Multiplicity, double counting and recovery, line 32.** Fix the actual system and list all $`D`$ of its roots at the chosen assignment on the generic open. Take disjoint neighborhoods with compact closures in the torus. Each simple root has a unique nearby simple branch, on a common coefficient neighborhood by finiteness. For one sufficiently late perturbed system these $`D`$ branches coexist with $`p_j`$ outside the union of the closures. They are $`D+1`$ distinct simple roots of that one system. The [torus upper bound, Li and Wang, Theorem 1.1](https://www.math.kth.se/math/GRU/2007.2008/SF2716/PAPERS/BKK.Li.pdf#page=1) gives $`D+1\le M(n,m)`$ even if there are other components. Alternatively all $`D+1`$ simple roots persist under one further generic unrestricted perturbation.

The perturbed system can violate every binding coefficient relation. Only the upper bound is applied to it. The original list already included every torus solution, with multiplicity one. Any proposed additional constrained root would itself persist and consume another slot in that same upper bound. The proof needs neither a count of projective intersection multiplicities nor a claim that the boundary point is isolated. The nonzero corner and descent above exclude extra affine or relabeling contributions.

## Part II §2 — pass on maximizers and rigidity

I checked lines 38–62 directly for groups of $`L`$ rows and $`H`$ columns. In the next sections $`M`$ denotes the block matrix. Its margins are $`H`$ and $`L`$, so $`W=5M-\mathbf1`$ is integral, nonzero and has zero margins. At fixed size its score is five times the $`M`$ score minus $`ab`$.

* **Local maximum.** In each cycle the selected rows give a column vector equal to an indicator minus its cyclic shift. For lengths 2 and 3 this is either zero or a single $`+1,-1`$ pair. The absolute score is bounded by the number of cycles and the two selected and two unselected counts. Complement to the smaller sizes, choose the desired sign once in each of the required distinct cycles, then use neutral fillers. Thus the minimum formula is exact, also for odd unequal lengths. A transposition giving $`+1`$ necessarily selects one row and the same column.
* **Compression.** In the relaxed score $`uv+\min(u,L-u,v,H-v,5)`$, for fixed $`u`$ the change of the minimum in a unit row step is either zero or one fixed signed unit as $`v`$ varies. Thus every unit mixed difference of the score is nonnegative. This proves the sorting inequality by telescoping. A joint transfer gains the two old gaps plus 2 in products and loses at most 2 in minima. The sum of squares strictly increases. Once there is at most one jointly partial position, a single-list transfer changes two partial counts, since the relevant total has nonzero remainder. If both corresponding counts in the fixed list are extreme, the affected minima stay zero. Otherwise exactly one is partial and the two counts differ by at least one, paying for any drop in the sole affected minimum. A single-list transfer creates no new partial position. The final value is $`kLH+xy+f_5(x,y)`$, attained with group 0 partial.
* **Equality case.** For $`5\le x\le L-5`$, $`5\le y\le H-5`$, the final distinct levels in either sorted list are separated by at least five. For a last joint transfer, even if resorted, each resulting pair differs by at least five, so both old gaps were at least three. The gain exceeds any possible loss. For a last single transfer the unchanged compressed list has the same full/partial/empty pattern, so its gap there is at least five. There is only one possible nonzero minimum and it ends at five. Hence a configuration requiring any transfer scores strictly below the final value even in the relaxation. With both original multisets compressed, their total bonus is at most five. A mismatched pairing of distinct levels loses product strictly, and an ordinary partial block loses a bonus unit. This proves exhaustiveness, including $`k=0,4`$.
* **Outside the diagonal squares.** Write $`b'=5H-b`$. The condition $`\lceil a/L\rceil\le\lfloor b/H\rfloor`$ permits disjoint groups for selected rows and omitted columns. Nonnegativity of $`M`$ bounds the score by $`Ha`$, attained by these rectangles. Reversing via double complementation covers the other orientation. The two descriptions overlap only when $`a/L=b/H`$ is integral. Their union misses exactly the open common-index squares. Inside a square saturation on the row side would require $`x(H-y)=f_5(x,y)\le\min(x,H-y)`$, forcing $`x=H-y=1`$. The other corner follows by complementation. Additional ties outside the rigid region are harmless because the rank proof uses subsets of winners.

## Part II §3 — pass on the translate and identical cancellation

**Existence, lines 66–73.** Write $`O_u,I_u`$ for outgoing and incoming products and $`R_u,C_u`$ for products of margins in group $`u`$. The residual block condition is $`R_u/O_u=C_u/I_u`$. All five balances multiply to the identity. Entries from ordinary reference rows to the central reference column can realize the four ordinary ratios, leaving the central ratio automatic. This avoids all protected labels. Choose $`\lambda^4=r_K/c_K`$, so the prescribed $`B`$ margins are compatible. Placing ones in its free chart and filling the rest gives a choice depending only on margins and $`\lambda`$. The four $`z`$ multipliers have product 1 in each affected row and column.

**Reference entries.** Write $`O_i`$ for the external product of protected row $`i`$ and $`I_j`$ for that of protected column $`j`$. The remaining entries at the special reference column and row are exactly $`1/O_i`$ and $`1/(\lambda I_j)`$ respectively. They agree within the specified pairs. This checks the cases in which one or both reference labels occur. Products to each selected whole group agree separately by requirement 2. All other interactions between a protected label and an unprotected nonreference label inside group 0 are 1.

**All maximizing terms, lines 75–84.** In every rigid size and for every choice of full groups, neutral subsets and the three other matching pairs, the four remaining choices are exhaustive and disjoint. Their only varying factors are $`g_i h_i g_j h_j B_{ii}B_{ij}B_{ji}B_{jj}`$ times the indicated $`z`$ or $`z^{-1}`$. Only the forward cross entry carries that multiplier. Thus the same $`A z+D/z`$ divides every such subtotal. For each fixed compatible margin tuple and each fourth root, $`A,D`$ are nonzero polynomials in the axes by distinct monomials and nonzero entries. On the finite cover above, take the product of $`AD`$ over the four choices of $`\lambda`$. It descends and is nonzero, so its complement of zeros is open and nonempty even with margins varying. Take $`z^2=-D/A`$ there. No algebraic global branch is needed.

All constraints on varying entries are monomial after dividing by a base point. Completions are Laurent monomials with an inverse by projection. Taking the identity component preserves the whole rational logarithmic kernel in characteristic zero. This proves cancellation identically on the stated translate for all $`5(L-9)(H-9)`$ sizes, including any complementary equation in this set. Cancellation on the translate does not delete a coefficient of the full system.

## Part II §4 — pass on simultaneous choices at saturation

I checked equations as distinct sizes, including each complementary equation separately unless it was already counted. For a saturated rectangle the character on a fixed margin fiber is that of its excluded rectangle with a minus sign in additive notation. Double complementation changes no exponent. Hence one may work entirely with the excluded rectangles.

**Decomposition, lines 88–99.** Splitting off a constant block, centered row and column profiles and a zero-margin residual is a direct sum over $`\mathbb Q`$. Balances constrain only the totals. Pair equalities remove two row-profile dimensions in each of four outgoing blocks and two column-profile dimensions in each of four incoming blocks. The zero-margin pieces are unrestricted, and ordinary internal parameters are separately free. The completion terms in diagonal blocks are irrelevant on disjoint-group exclusions.

**Cuts, line 101.** The four sizes with $`\alpha+\beta=5`$ and both sides whole have cut values $`(5-2\alpha)\sum_{u\in S}t_u`$ on $`s_{uv}=t_u+t_v`$, $`\sum t_u=0`$. This family is balanced. The coefficient never vanishes, and set swaps span four dimensions for each size. Equal spaces for complementary sizes still allow independent choices. The other whole-group equations number $`2(1+2+3)=12`$.

**One partial group, line 103.** Given a partial row group and any $`\beta`$ other column groups, the remaining $`\alpha-1`$ row groups fit. Row swaps against the whole column groups annihilate the column and zero-margin pieces. For $`\beta=1,2,3`$ the subset indicators span four dimensions by swaps and nonzero total. For $`\beta=4`$ one sees only the aggregate at each row group, giving $`5(L-1)-2`$ dimensions for $`2(L-1)`$ requests. Taking these first, the remaining equations fill the row space of dimension $`20(L-1)-8`$ after eight reservations. Interchanging the sides replaces $`L`$ by $`H`$ and outgoing by incoming. This gives an independent column batch.

**Two partial groups, line 105.** Any two distinct specified groups can be partial because $`\alpha+\beta\le5`$. Alternating a row swap and a column swap isolates an arbitrary tensor of label differences within that block. The ordinary dot pairing is nondegenerate on centered lists, so these tensors span the dual on the zero-margin pieces. Both the dimension and the number of equations are $`20(L-1)(H-1)`$. Earlier choices vanish on these pieces.

**Internal zeros, line 107.** The 12 whole and 16 one-sided reservations have $`\alpha+\beta\le4`$. The remaining row and omitted-column capacities after using one common cell require at most four other groups. The five extra exclusions use $`k`$ and $`4-k`$ whole groups plus that cell. Their five complements are separate. There are $`4\cdot12=48`$ ordinary negative positions, all away from the references. The restriction of each of these exclusions reads only its selected cell among the ordinary internal coordinates. Differences have rank 47 for each of 38 requests. All earlier disjoint choices vanish there. These 38 choices vanish on the remaining ordinary internal directions.

In all these arguments a new batch is tested on directions annihilated by the previous batches. Projecting a linear dependence to the last such directions forces its last coefficients to vanish. Induction proves simultaneous independence. A dimension budget without the annihilation checks would be insufficient.

## Part II §5 — pass on the remaining sizes

**Completion and signs, lines 111–119.** A unit change in one free ordinary entry produces the signed four-corner rectangle with the two references. Pairing gives exactly $`(u_i-u_o)(v_j-v_o)`$, using the respective references. Full blocks give zero. A single complement reverses the desired local sign, a double complement preserves it. A half-size subset can be used directly. The transpose uses the predecessor to get a negative row at a prescribed column.

**Equal smaller sizes.** For $`d=e=1`$ the ten negative cases are already in the internal-zero batch. The ten positive cases have at least 44 dimensions by diagonal differences. For $`2\le d=e\le4`$, fix two triples, vary one label in each and alternate the four forms. The within-triple pieces and interactions with fixed labels cancel. Projection to one cross block gives a tensor of two differences on three labels, of span dimension four for either sign. No deleted negative positions occur there. Six disjoint unordered pairs of triples in each of four blocks give at least 96 dimensions per equation. Even counting the ten earlier choices, only 70 are needed. All these choices vanish on both mixed sets of coordinates.

**Unequal smaller sizes.** For $`d<e`$, neutral swaps are possible since $`1\le e-d<H-12`$. Subtracting the reference value and deleting the reference maps the centered neutral list isomorphically to $`H-13`$ coordinates. In the swap-with-reference basis its matrix is $`I+\mathbf1\mathbf1^t`$, of determinant $`H-12`$. The active indicators span eight within-triple differences plus four dimensions on the totals for $`d<4`$, or one dimension on the totals for $`d=4`$. This gives the respective $`48(H-13)`$ and $`36(H-13)`$ bounds. A reference swap may change active-by-active terms. It has zero neutral-row by active-column restriction because the smaller row subset uses only active labels, up to complement. This leaves the transposed batch independent.

## Part II §6 — pass on unequal pairs and the cutoff

**Counts, lines 121–141.** For fixed $`d\le4`$ there are two choices of $`x`$ and $`H-1-2d`$ choices of $`y`$ with $`e>d`$ in each of five squares. This counts a middle label once even when $`H`$ is even. For a side length $`s=H`$ or $`L`$ the two rank margins are

```math
36(s-13)-10(s-9)=26s-378,\qquad
48(s-13)-(40s-240)=8(s-48).
```

The $`d=4`$ requests go first. The second margin is exactly zero at 48 and negative at 47. This explains 240 as a sufficient cutoff for the allocation in the draft. It proves no lower bound on the first failing bidegree. Every other filler, reference and capacity condition above holds at 48 and on larger sides. No comparison between the two side lengths is required.

The rectangular count expands to

```math
4+[20(L-1)-8]+[20(H-1)-8]+20(L-1)(H-1)+38+70
+(40H-240)+(40L-240)+5(L-9)(H-9)
=(5L-1)(5H-1).
```

For whole-group boundaries equality in $`a/L+b'/H\le5`$ under (5) forces equality of each quantity to its ceiling. The double complement then already occurs once in the list of whole-group cuts. This avoids counting it a second time. The rectangular tensor Jacobian, cancellation and descent were checked above. The square example at 250 is the first worked case in the submission, with 240 covered by §6.

## Independent computation and Part II §7 — pass

I rebuilt the checks using Python integers and modular elimination. My programs read no draft code or data. The draft verifier was run separately with bytecode writes disabled and passed its square partition, generating-rank and maximum tests. Its own caveat is accurate. Those generating ranks alone do not certify a simultaneous selection.

| Quantity | $`(250,250)`$ | $`(240,265)`$ | $`(240,240)`$ | $`(255,240)`$ |
|---|---:|---:|---:|---:|
| Interior sizes | 62,001 | 63,096 | 57,121 | 60,706 |
| Canceled | 8,405 | 8,580 | 7,605 | 8,190 |
| Cuts | 4 | 4 | 4 | 4 |
| Row profiles | 972 | 932 | 932 | 992 |
| Column profiles | 972 | 1,032 | 932 | 932 |
| Two partial groups | 48,020 | 48,880 | 44,180 | 47,000 |
| Internal zeros | 38 | 38 | 38 | 38 |
| Equal smaller sizes | 70 | 70 | 70 | 70 |
| Smaller row side | 1,760 | 1,880 | 1,680 | 1,680 |
| Smaller column side | 1,760 | 1,680 | 1,680 | 1,800 |
| **Selected rank** | **53,596** | **54,516** | **49,516** | **52,516** |

Every row from cuts through smaller column side gives both the number of equations and the achieved rank on the indicated test directions. The bottom row is the total rank for **one actual exponent difference per uncanceled size**.

1. [winners.py](winners.py) enumerates the active row masks in each block. For a fixed row set, the best columns are the highest column sums, with a binomial count at the threshold tie. Neutral rows change every column by the same amount. I convolved the five blocks over all count splits using maxima and exact counts of labelled winners. I checked the predicted maxima, strict positivity of the corresponding $`W`$ maxima and complementary counts at every interior size. In the rigid range the labelled count was exactly
   ```math
   \binom4k 2^5\binom{L-10}{x-5}\binom{H-10}{y-5}.
   ```
   All listed rectangles attain the score, so equality of this count rules out hidden maximizing terms. This method counts even very large tie sets without materializing them.
2. [referee_check.py](referee_check.py) starts from the computed score and the two capacity bounds to decide saturation and orientation. It checks the two full labelled rectangles selected at each remaining size by restoring complements, counting labels and rescoring. It checks coverage without repetitions. The rank computations use $`\mathbb F_{65537}`$. A full rank minor modulo this prime gives the same lower bound over $`\mathbb Q`$. All coordinate denominators here are invertible at the prime.
3. To keep the matrix small, I evaluated the successive restrictions proved above. A row profile can be specified by differences from its reference value, merging protected classes, because its zero sum determines that reference. The one-partial calculation then breaks into four-column subset matrices. For the largest batch the checker swaps one row against the last row at an omitted-column prefix. On the zero-margin directions $`(e_i-e_{\rm last})\otimes(e_j-e_{j+1})`$ only one adjacent column difference survives. At $`(250,250)`$ this gives 980 matrices of rank 49. At $`(240,265)`$ it gives 1,040 of rank 47. The checker forms every row before reusing ranks of identical matrices. For the internal zeros it compares 38 distinct positions with a common 39th. For equal smaller sizes I obtained within-block generating ranks 11 at $`d=1`$ and 53, 51, 32 at $`d=2,3,4`$ for each allowed sign. For the unequal batches the code uses neutral swaps against the reference and ranks the resulting active indicators for each neutral coordinate. This computes a block triangular rank certificate, without assuming generic vectors in the spans. The output of [referee_check.py](referee_check.py) records the partitions, ranks and digests of the ordered pairs of witnesses.
4. [cancellation.py](cancellation.py) is an additional exact finite-field stress test over $`\mathbb F_{1000003}`$. For each size pair it constructs two different arrays with common nonzero margins, axes, $`B`$ and $`z`$, checks their completions and evaluates the rigid sums. For each of 16 full-group patterns it removes the common nonzero whole-group factor, enumerates all 32 matching choices and both reference inclusion bits, and sums all remaining neutral choices using elementary symmetric coefficients. This evaluates the sums without inserting the four-term cancellation. All 26,896, 27,456, 24,336 and 26,208 subtotals respectively vanished at each of the two points. A control with the same edge data and $`z=1`$ had every subtotal nonzero in these runs. See the output of [cancellation.py](cancellation.py). These specializations check the implementation. The proof of generic cancellation is the factorization in §3.

To reproduce from this directory use Python 3.10 or newer with assertions enabled. The measured peak resident memory of each run was under 65 MiB.

```sh
ulimit -v 1300000
python3 -B referee_check.py
python3 -B cancellation.py
python3 -B ../checks/verify_boundary.py
```

## What I did not check

* I did not compute the enormous mixed volumes or solve the full large torus systems. The bound and the strict inequality are deductive. The amount of the loss beyond the guaranteed one per assignment is unknown here.
* I did not enumerate every labelled maximizer individually, check every pair of dimensions computationally, or use finite fields to infer a characteristic-zero genericity statement about cancellation.
* I did not re-referee the width-three deformation, permutation formula, lower-width counts, Lean proofs, the earlier $`(4,3)`$ certificate or the disputed numerical table entry for $`(6,3)`$. None supplies a premise for strict loss.
* I did not establish a first failing size, a real or positive count, a literature priority claim or a formal verification. I checked arXiv:1711.06865v1 for interpretation of the question. The unreviewed material in the companion file is outside this verdict.
