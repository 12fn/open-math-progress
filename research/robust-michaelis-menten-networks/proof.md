# Michaelis–Menten means for every assignment of rates

[Overview](README.md) · [Credit](PRIOR_WORK.md) · [Minimum size](minimum.md) · [Lean scope](lean/faithfulness.md)

For the example alone, go to [Section 5](#5-counterexample-with-reversible-internal-edges). Sections 2–4 prove the two graph tests. Sections 6–11 give further results.

## 1. Setting and main results

Stop the process at a product release. All release edges now point to a cemetery vertex $`0`$, even releases followed by reset to their own tail. The other vertices are transient enzyme states. Each edge $`e`$ has rate $`k_e x^{\ell_e}`$, with $`k_e>0`$, $`x>0`$ and $`\ell_e\in\{0,1\}`$. Rates are independently variable unless specified otherwise. Parallel edges are allowed. Ordinary self events can be deleted by thinning. Write $`t=1/x`$. Restart independently from a fixed probability row $`\rho`$ on enzyme states. Discard states unreachable from its support before killing. Require that every remaining state can reach $`0`$. Otherwise a turnover is infinite with positive probability. Let $`n`$ be the number of remaining enzyme states.

A tree has one outgoing edge at each enzyme state, all paths ending at $`0`$. A forest with extra root $`j`$ omits the outgoing edge at $`j`$, all paths ending at $`j`$ or $`0`$. It is **visible** if at least one state in the restart support goes to $`j`$, allowing a path of length zero. The degree of a tree or forest here counts its label-one edges.

**Theorem 1 (mean).** The mean is $`A+B t`$ for all positive rate assignments if and only if

1. all trees have the same degree $`d`$,
2. every visible forest has degree $`d`$ or $`d-1`$.

Each indicated degree that occurs gives a strictly positive coefficient for every assignment, in the order $`A,B`$. Require both degrees if both parameters must be positive. More generally the mean is always a polynomial in $`t`$ of degree at most $`p`$ exactly when condition 1 holds and the visible degrees lie in $`[d-p,d]`$. Its support in $`t`$ consists of the differences $`d-f`$ for visible degrees $`f`$. In particular the probabilities in $`\rho`$ matter only through their support.

For $`a=0,1`$, keep just the edges of label $`a`$ on the **pruned vertex set including the cemetery**, retaining isolated vertices. Write $`c_a`$ for the number of closed strongly connected components excluding the cemetery component. Closed means no outgoing edge to another component. A singleton without exits counts.

For $`A,B>0`$, the [noise formula](https://doi.org/10.1111/febs.12545) asks that $`(Ax+B)^2r`$ be quadratic, meaning of degree at most two. Here $`r`$ is variance divided by squared mean. The endpoint coefficients are positive by the phase-count bound in Section 8, so the polynomial can be written in the authors' parameters. We also use this polynomial condition as the definition of the noise test in degenerate cases where $`A`$ or $`B`$ vanishes.

**Theorem 2 (noise).** Among the graphs of Theorem 1 with $`p=1`$, the following are equivalent.

* The polynomial condition of Eq. 23 holds at even one positive rate assignment.
* It holds at every positive rate assignment.
* $`c_0+c_1=n`$.
* The mean from **each** remaining enzyme state is affine in $`t`$ at all rates.
* Every forest, including invisible ones, has degree $`d`$ or $`d-1`$.

The component equality alone implies both robust identities. In this case every raw moment of order $`q\ge1`$ is a polynomial in $`t`$ of degree at most $`q`$ from every start, with nonnegative coefficients. Section 5 gives an internally reversible counterexample to the implication from the robust mean alone.

Indeed, with $`m=\mathbb{E} T=A+Bt`$ and $`r=\operatorname{Var}(T)/m^2`$,
```math
 (Ax+B)^2r=x^2\operatorname{Var}(T).
```
Thus the desired identity is equivalent to $`\mathbb{E} T^2`$ being a polynomial in $`t`$ of degree at most two. The same equivalence uses degree $`2p`$ for the variance and second raw moment if the mean has degree at most $`p`$.

## 2. Tree identities and the necessity of one tree degree

The forest formula for the mean, and hence sufficiency in Theorem 1, follow directly from [Nam and Gunawardena (2025), Theorem 6](https://doi.org/10.1007/s11538-025-01524-z). We give the determinant argument to make the necessity proof self-contained.

Let $`M=M_0+xM_1`$ be the negative transient generator, acting on columns. Row $`i`$ is the sum of $`k_ex^{\ell_e}(e_i-e_j)^T`$ over its outgoing edges $`i\to j`$, using coordinate columns and $`e_0=0`$. For fixed rates and $`x`$, each state has a positive chance to follow an exit path within one time unit. The minimum of these finitely many chances is positive. Iteration gives a geometric tail bound in integer time. Hence
```math
 G=M^{-1}=\int_0^\infty e^{-sM}\,ds,\quad
 u=\rho G,\quad h=G\mathbf{1},\quad
 \mathbb{E}_\rho T^q=q!\rho G^q\mathbf{1}.
```
The killed transition probabilities solve the finite forward equations, so $`u_i`$ is expected occupation time, strictly positive by reachability. The moment identity follows by integrating survival against $`qs^{q-1}`$ and integrating by parts, or by integrating the semigroup on a $`q`$-fold positive orthant and slicing at fixed sum. In particular $`\mathbb{E} T^2/2=uh`$.

Write $`D=\det M`$. A tree or forest weight is the product of its rates including powers of $`x`$. Then
```math
 D=\sum_{\text{trees}}w,\qquad
 DG_{ij}=\sum_{\text{forests rooted at }0,j:\ i\leadsto j} w.
```
For the determinant, expand multilinearly in rows. A directed cycle gives a row dependence, and for a tree ordering by distance to the root gives determinant one after the weights are removed. For the second formula replace row $`j`$ by $`e_i^T`$, giving the cofactor at $`(j,i)`$. Cycles again vanish. In a forest, modulo the remaining rows, $`e_i^T`$ equals $`e_j^T`$ or zero according to its root. In the first case the replacement closes the tree by $`j\to0`$ of weight one. This also proves that $`Du_j`$ is independent of every outgoing rate at $`j`$. Its nonzero monomials are precisely those visible at $`j`$, weighted by the restart mass in the $`j`$-component.

Here is the cancellation argument. It applies whenever the robust mean is a Laurent polynomial, allowing arbitrary finite integer powers of $`x`$.

* Multiply every rate out of $`j`$ by a common factor $`s>0`$. This multiplies column $`j`$ of $`G`$ by $`1/s`$ and leaves all other columns alone. Subtracting the means at $`s=1,2`$ isolates $`u_j/2`$. Thus each $`u_j`$ is Laurent.
* Vary one edge rate constant out of $`j`$ with the others fixed. The nonzero polynomial $`Du_j`$ is fixed. Remove the lowest $`x`$ power of $`D`$ and make it monic. The result divides that fixed polynomial in $`\mathbb{R}[x]`$, because it has no factor $`x`$ and the quotient before normalization is Laurent. There are only finitely many monic divisors by polynomial factorization. The normalized coefficients vary continuously, with highest and lowest degrees fixed by positivity. They are constant on the connected positive half-line.
* Changing one coordinate at a time now shows $`D(x)/D(1)`$ is independent of all the rates. For any chosen tree, set its constants to one and all others to $`\varepsilon>0`$. Only this tree survives as $`\varepsilon\downarrow0`$. Thus the common ratio is $`x^d`$ for the degree of **every** tree.

Once $`D=D(1)x^d`$, all entries of $`G`$ are Laurent polynomials with nonnegative coefficients. The visible forest formula gives Theorem 1 in both directions. This proof does not infer absence of common factors from positivity alone.

**A second proof of the one-rate step for an affine mean.** View all functions here as functions of $`t`$. Let $`D_1,D_2`$ be determinants at two values of one edge constant, with common occupation numerator $`N`$ at its tail. The two occupations $`U=N/D_1`$ and $`V=N/D_2`$ are affine by row scaling. At the midpoint rate, row multilinearity gives occupation $`2UV/(U+V)`$, also affine. For any $`s,t>0`$, put $`(a,b)=(U(s),V(s))`$ and $`(c,d)=(U(t),V(t))`$. The midpoint identity in the argument gives
```math
 0=\frac{(a+c)(b+d)}{a+b+c+d}-\frac{ab}{a+b}-\frac{cd}{c+d}
 =\frac{(ad-bc)^2}{(a+b+c+d)(a+b)(c+d)} .
```
Consequently $`D_1(s)D_2(t)=D_1(t)D_2(s)`$ by cancellation of the positive numerators. The rate-independent normalized determinant follows as before. This is the argument in the Lean theorem `Robust.one_rate`.

## 3. A bound on the remaining means

We prove the key implication at fixed rates. We use the fact that a Laurent polynomial is a finite sum of integer powers, including possibly negative powers. Assume $`D`$ has one degree, $`m=A+Bt`$, and $`\mathbb{E} T^2=O(1)`$ as $`x\to\infty`$ and $`O(t^2)`$ as $`x\to0`$. We show $`h_i=O(1)`$ at infinity and $`O(t)`$ at zero for **all** $`i`$. Positivity of the Laurent coefficients implies $`u_i=a_i+b_i t`$ with $`a_i,b_i\ge0`$ and $`a_i+b_i>0`$.

At either end let $`z`$ tend to infinity. Use the following scales.

| End | $`z`$ | $`L`$ (allowed mean size) | minimum order of $`u_i`$ | minimum order of any edge rate |
|---|---|---|---|---|
| large $`x`$ | $`x`$ | $`1`$ | $`1/z`$ | $`1`$ |
| small $`x`$ | $`t`$ | $`z`$ | $`1`$ | $`1/z`$ |

Suppose the set $`S`$ of states where $`h_i/L`$ is unbounded is nonempty. By Laurent integrality $`h_i\ge c zL`$ throughout $`S`$ for some $`c>0`$ and all large $`z`$. Off $`S`$ we have $`h_i\le C L`$, including $`h_0=0`$. Define the flow $`f_e=u_i k_e x^{\ell_e}`$ on an edge out of $`i`$. The total entering mass $`I=\rho(S)+\sum_{\text{enter}} f_e`$ equals the total exiting flow by $`uM=\rho`$. Either $`S`$ meets the support or a reachable edge enters it. The table gives $`I\ge c'/z`$ in both cases.

Summing $`u_i(Mh)_i`$ over $`S`$, then using balance at each state, gives
```math
 \sum_{i\in S}u_i
 =\sum_{i\in S}\rho_i h_i
 +\sum_{i\to j\ \text{entering}} f_e h_j
 -\sum_{i\to j\ \text{exiting}} f_e h_j
 \ \ge\ I(c z-C)L .
```
Consequently $`uh\ge c zL\sum_S u_i`$ grows at least as a positive constant times $`zL^2`$, a contradiction. The two endpoint bounds follow. Since each $`G_{ij}`$ is nonnegative and bounded by $`h_i`$, its only possible powers are $`1,t`$ (constant and linear). The forest formula now controls *all* forests by taking $`i=j`$.

## 4. Why the component count works

For the killed matrix $`M_a`$ of one label, $`\dim\ker M_a=c_a`$. Indeed a harmonic vector with cemetery value zero is constant on each closed component by the maximum principle. Every other state hits a closed component almost surely by the finite path argument, and its value is uniquely the expected boundary value. This also extends arbitrary component values to a harmonic vector. Hence $`\operatorname{rank} M_a=n-c_a`$ at every positive assignment.

Suppose $`G=C+tE`$. Comparing coefficients in $`MG=I`$ gives
```math
 M_1 C=0,\qquad M_0 E=0,\qquad M_0 C+M_1 E=I.
```
As $`C+E`$ is invertible, $`n\le c_1+c_0`$. Invertibility of $`M_0+M_1`$ also gives $`\operatorname{rank} M_0+\operatorname{rank} M_1\ge n`$, proving equality. Conversely, under equality the two kernels have zero intersection and span the space. Split $`(M_0+M_1)^{-1}v=w_1+w_0`$ with $`w_a\in\ker M_a`$. Then $`Gv=w_1+t w_0`$ by direct multiplication. This works for every rate assignment, and the two coefficient matrices are nonnegative by the endpoint limits.

These implications and Section 3 prove Theorem 2. In particular if every starting mean is affine, the original mean is robust and the nonnegative Laurent expansion of each row forces $`G=C+tE`$. Conversely this matrix identity gives the moment claims by multiplication. Column multilinearity of the determinant shows its only possible degree under the rank equality is $`\operatorname{rank}M_1=c_0`$ (a term using too many columns of either matrix vanishes). Thus $`d=c_0`$ and $`n-d=c_1`$.

## 5. Counterexample with reversible internal edges

Use four states $`S,B,C,D`$ and restart at $`S`$. The complete transition list is

| Pair | Forward | Reverse |
|---|---:|---:|
| $`S,B`$ | $`a`$ | $`b`$ |
| $`B,C`$ | $`cx`$ | $`h`$ |
| $`S,D`$ | $`fx`$ | $`g`$ |
| $`D\to S+P`$ (product) | $`k`$ | absent at zero product |

Here $`h`$ in the table is a scalar rate constant. All seven constants vary independently. The free states are $`S,B`$ and the bound states are $`C,D`$. There is one net substrate consumed per turnover. The $`B,C`$ excursion can bind and unbind many times. The internal undirected graph is a tree, so it admits detailed balance for arbitrary constants. More explicitly equilibrium weights relative to $`S`$ are $`1,a/b,acx/(bh),fx/g`$. For equilibrium constant $`K`$ in the convention $`[P]_{\mathrm{eq}}=Kx`$, a reverse product transition of rate $`(fk/(gK))[P]`$ enforces equilibrium also on the product pair, and vanishes at zero product.

Write $`H_i`$ for remaining means. Integrated balance, or multiplication by $`M`$, gives
```math
 u_D=1/k,\qquad u_S=\frac{g+k}{fk}t,\qquad
 u_B=\frac{a}{b}u_S,\qquad u_C=\frac{cx}{h}u_B .
```
Their sum is robustly affine with both coefficients positive. But
```math
 H_B=H_S+(1+cx/h)/b,\quad H_C=H_B+1/h,\quad
 H_D=(1+gH_S)/(g+k).
```
Indeed the two equations for the side branch are $`b(H_B-H_S)+cx(H_B-H_C)=1`$ and $`h(H_C-H_B)=1`$. Thus $`u_C H_C`$ alone grows linearly at high $`x`$, whereas $`m`$ stays bounded. Equation 23 fails for **every** positive assignment. In the count test $`c_0=1`$ (the free pair), $`c_1=2`$ (the two bound singletons), $`n=4`$.

At all constants one the result is
```math
 m=3+4t,\qquad
 \operatorname{Var}(T)=19+24t+16t^2+4x,\qquad
 (3x+4)^2r=4x^3+19x^2+24x+16 .
```
Indeed $`u=(2t,2t,2,1)`$ and $`H=(m,m+1+x,m+2+x,(1+m)/2)^T`$, yielding the formula by $`2uH-m^2`$. The first jump from $`S`$ chooses the side branch with probability $`1/(1+x)`$ at these rates. Its expected return time is $`1+x`$. This compensation in the mean leaves a growing second moment.

Only $`u_C H_C`$ contributes a positive power of $`x`$ to $`uH`$. Thus at arbitrary rates the cubic coefficient in $`x^2(2uH-m^2)`$ is $`2ac^2(g+k)/(b^2fh^2k)>0`$.

[Kumar, Adhikari and Dua, Fig. 1(e)](https://arxiv.org/pdf/2010.00758#page=3) already draw this graph. The unit case is also implicit in [Kumar, Maity and Dua, Eq. A1](https://arxiv.org/pdf/1501.06144#page=22) by deleting bound switching and second catalysis. [Prior work](PRIOR_WORK.md) gives the correspondence. We claim no priority for the underlying equations. The tuning-based result in [the earlier example](../enzyme-noise-counterexample/README.md) is separate and is not used in this proof.

## 6. More concentration powers and higher moments

Let $`F=\operatorname{adj}M`$ and let $`D`$ have one degree $`d`$ as in Theorem 1. For every $`q\ge1`$,
```math
 \mathbb{E}_\rho T^q/q!=\frac{\rho F^q\mathbf{1}}{D(1)^q x^{qd}} .
```
The numerator has nonnegative coefficients. Its degrees are exactly the sums of degrees of $`q`$ forests, starting at a support vertex and each time following the current vertex to the extra root, which becomes the next current vertex. Thus a moment support requirement $`J`$ in $`t`$ holds exactly when all these sums belong to $`qd-J`$. In particular, given a robust mean of degree at most $`p`$, the degree-$`2p`$ variance law is equivalent to all two-forest sums lying in $`[2d-2p,2d]`$. There is no further cancellation test. For $`p=1`$ Section 4 eliminates even this computation. For any $`p\ge1`$ the mean alone is insufficient even at exact degree $`p`$. Append in series to Section 5 a chain with $`p`$ successive label-one advances to release and a constant return to the beginning of this chain from every intermediate state. With advance constants $`\lambda_i`$ at $`i=1,\ldots,p`$ and return rates $`\mu_i`$ at $`i>1`$, expected occupations $`v_i`$ satisfy
```math
 v_p=t/\lambda_p,\qquad v_i=(1+\sum_{j>i}\mu_j v_j)t/\lambda_i .
```
These are the flow balances across each cut after $`i`$. Their sum has exact degree $`p`$, and no contribution to the variance can remove the independent first stage's high-concentration divergence. In the series connection replace the first release by entry into the chain, keeping its rate. The advances can represent successive captures if returns discard accumulated substrate.

**No gaps in a robust polynomial.** For pipeline graphs the exclusion of a pure higher Hill law already follows from [Nam and Gunawardena (2023), Eq. 14](https://pmc.ncbi.nlm.nih.gov/articles/PMC10656611/#s2-4). Their positive intermediate coefficients survive addition of block means. Here is the argument for general graphs.

If $`m`$ is robustly polynomial in $`t`$, write $`u=\sum_{j=0}^p u^{(j)}t^j`$ with nonnegative vectors. Suppose a coefficient at $`g\ge1`$ vanishes and a higher one is present. The part starting at $`g+1`$ multiplied by $`M_0+t^{-1}M_1`$ has only powers $`\ge g`$. The part through $`g-1`$ has only powers $`\le g-1`$. Since $`uM=\rho`$, the first product must vanish identically, contradicting invertibility. In particular an exact robust Hill mean $`A+B/x^\nu`$ with $`B>0`$ and $`\nu>1`$ is impossible. Even at fixed rates the leading exponent at zero of a rational function is integral. Other specified supports of a polynomial in $`1/x`$ can be tested directly by Theorem 1. These conclusions use binary edge labels.

**Exactly one irreversible capture.** As a special case, if every possible walk to release from the support uses exactly one label-one edge, a robust mean always gives Eq. 23. For each state the number of labels still to be used is well-defined by concatenating any prefix and suffix. This partitions states into pre- and post-capture parts, with no returns from the latter. From a pre-capture state one can reach capture via a simple constant-edge path followed by a label-one edge. At $`x\le1`$ the chance of following this route within a fixed time is bounded below by a positive constant times $`x`$ (integrate each prescribed jump density over one unit, using bounded total rates). At $`x\ge1`$ instead choose a path up to the **first** vertex with a capture exit, so previous rows are constant and capture within one unit there has probability bounded away from zero. The post-capture part takes bounded mean time by transience and has no label-one exits. Iterating the uniform success probability over bounded time blocks gives $`h=O(1+t)`$ from every state. The Laurent conclusion of Section 2 and Theorem 2 apply. The same argument works for a fixed number of captures on every walk by splitting into successive layers.

## 7. Release-dependent restarts

For each release edge $`e`$ prescribe a probability row $`p_e`$ for the next starting state, independent of rates, concentration and earlier history. Conditional on the previous release identity, use Theorems 1 and 2 separately with $`\rho=p_e`$ and prune separately. This tests identities required for each such conditional law. For the **stationary marginal** of one interval, the previous release weights can themselves change with rates and concentration. We give a separate characterization. There is no claim here about the long-time count variance for correlated cycles.

Retain a closed irreducible class of the continuing process with releases. Assume at least one product event there. All vertices can then reach a release before restarting. Write
```math
 R_{ij}=\sum_{e\text{ releasing from }i} k_ex^{\ell_e}(p_e)_j,\quad
 b=R\mathbf{1}=M\mathbf{1},\qquad Q=M-R .
```
The negative continuing generator is $`Q`$. A reset to the same state contributes to both $`M`$ and $`R`$, cancelling in $`Q`$. Let $`T_i`$ be the weighted tree sum toward $`i`$ for the continuing graph, splitting release edges by their restart probabilities and ignoring zero branches. Put $`Z=\sum_i T_i b_i`$. Then
```math
 u_i=T_i/Z,\qquad \rho=uR,\qquad uM=\rho,\quad \rho\mathbf{1}=1 .
```
Indeed, $`T_i`$ is the principal cofactor at $`i`$ by the row proof of Section 2. Each is positive by irreducibility. Since $`Q\mathbf{1}=0`$ and the rank is $`n-1`$, its adjugate has identical rows $`(T_i)_i`$, which annihilate $`Q`$. This includes the one-state case with empty tree weight one. The embedded transition from one starting state to the next has matrix $`G R`$ by integrated event intensities. Thus $`\rho G R=\rho`$, and conversely any invariant starting row gives by multiplication by $`G`$ a left null vector of $`Q`$ with normalization $`ub=1`$, which is unique. All one-interval formulas use this event-stationary $`\rho`$.

**Stationary mean test.** All degrees of $`Z`$ must coincide, say at $`d_*`$. The degrees of all $`T_i`$ must lie in $`[d_*-p,d_*]`$ for a robust polynomial mean of degree at most $`p`$. These conditions are also sufficient. To prove necessity, scale all rates out of $`j`$ by $`s`$. Each $`T_i`$ for $`i\ne j`$ gains a factor $`s`$, $`T_j`$ stays fixed and $`Z`$ gains a factor $`s`$. This isolates $`u_j`$ as before. Varying a single rate out of $`j`$ leaves $`T_j`$ fixed, so $`Z(x)/Z(1)`$ is independent of rates by the divisor argument. Each monomial of $`Z`$ in the independent rates has just one $`x`$-degree, even with split edges, because the degree is the sum of the labels attached to those variables with multiplicity. Write the rate-independent ratio as $`P(x)`$. Comparing the coefficient of any one nonzero rate monomial on both sides of $`Z(x)=Z(1)P(x)`$ forces $`P(x)`$ to be a single power of $`x`$. The rest follows from positivity. Since $`\sum_i u_i b_i=1`$ is a positive Laurent sum, every release probability $`u_i k_ex^{\ell_e}`$ is constant in $`x`$ for fixed rates. Therefore so is $`\rho`$, and Section 6's no-gap proof holds here too.

**Stationary noise test.** Given the robust polynomial mean, a robust polynomial second moment requires that the *killed* determinant $`D`$ also have one degree. In fact scaling row rates by inverse speeds $`y_i>0`$ (multiplying by $`1/y_i`$) replaces $`u_i`$ by $`u_i y_i`$ and $`G_{ij}`$ by $`G_{ij}y_j`$. The coefficient of $`y_i^2`$ in half the second moment is $`u_iG_{ii}`$. It is Laurent, by interpolation at positive speeds, if the second moment always is. But
```math
 u_iG_{ii}=\frac{T_i F_{ii}}{Z D},
```
where the nonzero numerator is independent of every rate out of $`i`$. Since $`Z`$ already has one degree, the same divisor argument forces $`D`$ to have one degree. Once that holds the additional necessary and sufficient test for degree at most $`2p`$ is that the degrees of $`\sum_{i,j}T_i F_{ij}`$ lie in $`[d_*+d-2p,d_*+d]`$. All coefficients are nonnegative. For $`p=1`$ the answer simplifies again to $`c_0+c_1=n`$ for joint robustness of mean and Eq. 23. Indeed, necessity follows from Section 3 with the concentration-independent $`\rho`$ (every state is reachable from its support before release by irreducibility, taking a path after its last reset). For sufficiency, if $`G=C+tE`$, then $`GR`$ is a stochastic matrix of Laurent polynomials, hence constant in $`x`$ by boundedness at both ends. Its unique invariant row is constant, proving both identities. The same applies to all orders. These stationary tests concern robustness over rates. The implication from a **single** successful noise assignment in Theorem 2 used the fixed-reset hypothesis.

For several disjoint closed classes with releases, these tests apply per class. A mixture at turnover epochs with fixed positive class probabilities has the robust mean and second raw moment identities exactly when each class does. Necessity follows by scaling all rates of one class together, isolating its mean and second moment by subtraction since they scale by inverse first and second powers. For a specified initial law before stationarity one must specify how intervals are sampled. For example, for the interval after $`j`$ releases one uses the starting row $`\rho_{\mathrm{init}}(GR)^j`$ in the moment formula. Section 10 gives an identity test for such rational specifications.

## 8. Coefficient bounds and their sharp range

Assume joint robustness and $`A,B>0`$. Normalize by writing
```math
 \operatorname{Var}(T)=v A^2+2\gamma ABt+w B^2t^2,\qquad
 v=1/N_S,\quad w=1/N_L,\quad \gamma=\alpha/(N_LN_S).
```
This is [PNAS Eq. 4](https://cdn.ncbi.nlm.nih.gov/pmc/blobs/eb45/2936640/11720f3ffcf6/pnas.1006997107eq4.jpg) inverted, with $`K_M=B/A`$. The following are bounds for the graph model in Section 1, also valid for the event-stationary setting of Section 7 with the indicated restart law.

1. $`0<N_L\le c_0=d`$ and $`0<N_S\le c_1=n-d`$. In particular $`N_L+N_S\le n`$. Both upper bounds can hold simultaneously by putting $`d`$ equal label-one stages and $`n-d`$ equal constant stages in series.
2. $`\gamma\ge-1`$ and $`\gamma>-\sqrt{vw}`$. For a single restart vertex $`\gamma>-1`$. Thus for a single vertex $`\alpha>-\min(N_LN_S,\sqrt{N_LN_S})`$.
3. Over all finite sizes these constraints in item 2 and positivity of $`v,w`$ are exact for a fixed vertex, and likewise for arbitrary restart laws allowing equality at $`-1`$ when $`vw>1`$. In particular there is **no finite upper bound** on $`\alpha`$ even at fixed $`N_L,N_S`$. The proposed $`\alpha\le\max(N_L,N_S)`$ in the [2010 discussion of Eq. 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC2936640/?report=classic) need not hold in this class. The example below has an off-pathway state, so it does not test the proposal for the linear models of that paper.

### Endpoint bounds

We include a proof of the classical [Aldous–Shepp phase-count inequality](https://doi.org/10.1080/15326348708807067) used below. For any killed finite chain on $`s`$ transient states, allow also initial mass at the cemetery. Let $`l_i`$ be its mean time from state $`i`$, $`l_0=0`$. The variance is
```math
 \operatorname{Var}_{\mathrm{start}}(l_i)
 +\mathbb{E}\sum_{\text{jumps }i\to j}(l_i-l_j)^2 .
```
Indeed the expected sum is obtained by multiplying each edge rate by expected occupation of its tail. Summing the identity
$`\sum_{i\to j}q_{ij}(l_i-l_j)^2=2l_i-(M l^{\,2})_i`$
over occupations gives the second raw moment minus the initial average of $`l_i^2`$, where the square on the column is entrywise. The expected number of jumps is finite by bounded rates and finite mean. In each realized path erase loops, leaving at most $`s`$ jumps with the same telescoping difference $`l_{\mathrm{start}}`$. The sum of squares can only decrease and is still at least $`l_{\mathrm{start}}^2/s`$ by Cauchy–Schwarz. Hence variance is at least mean squared divided by $`s`$ for $`s>0`$. In particular it is strictly positive for positive mean.

For the high-$`x`$ endpoint take the closed noncemetery classes of $`M_1`$. Let $`H`$ be the matrix of probabilities to end in each such class under that label alone and $`W`$ the matrix of stationary rows of those classes extended by zeros. These exist and are unique on each class by the cofactor argument in Section 7, including singletons. Thus $`WH=I`$, $`H\mathbf{1}\le\mathbf{1}`$, $`W\mathbf{1}=\mathbf{1}`$. The columns of $`H`$ span the right kernel of $`M_1`$, and the rows of $`W`$ span its left kernel by dimension. Comparing coefficients also in $`GM=I`$ gives $`C M_1=0`$. Hence $`C=H Z W`$ for some square $`Z`$. Multiplying $`M_0 C+M_1 E=I`$ on the left by $`W`$ and on the right by $`H`$ gives $`(W M_0 H)Z=I`$, or
```math
 Z=(W M_0 H)^{-1}.
```
If there are no such classes then $`C=0`$, contrary to $`A>0`$. The matrix $`W M_0 H`$ is a negative transient generator. In a row of $`W`$ we average over a class where the corresponding column of $`H`$ is one and all others vanish. Thus off-diagonals are nonpositive and row sums nonnegative. Invertibility rules out a closed noncemetery class. Its Green matrix $`Z`$ gives the endpoint moments $`q!\rho C^q\mathbf{1}=q!\rho H Z^q\mathbf{1}`$, with missing initial mass placed at the cemetery. The phase-count inequality with $`s=c_1`$ gives $`v\ge1/c_1`$. At low $`x`$ apply the same argument to $`G/t=(M_1+t M_0)^{-1}`$, giving $`w\ge1/c_0`$. Section 7 ensures $`\rho`$ is constant in $`x`$ when needed.

The mixed coefficient in $`\mathbb{E} T^2/2`$ is $`\rho(CE+EC)\mathbf{1}\ge0`$, so $`\gamma\ge-1`$. For a fixed start $`i`$, $`G_{ii}>0`$ implies $`C_{ii}+E_{ii}>0`$. The mixed coefficient is then at least $`C_{ii}B+E_{ii}A>0`$. Finally at $`t=A\sqrt v/(B\sqrt w)`$ the variance must be positive, giving $`\gamma>-\sqrt{vw}`$. For fixed $`n`$ the same argument using the phase-count bound for all $`t`$ gives the further necessary inequality $`\gamma\ge 1/n-\sqrt{(v-1/n)(w-1/n)}`$.

**A small counterexample to extending the proposed upper bound.** Start in a free state with exit to a bound state at $`2x`$ and a competing excursion to another free state at rate $`\delta`$, returning at $`\delta`$. The bound state releases at rate one. The free-state part has occupations $`t/2,t/2`$ and the excursion state's remaining free time exceeds the starting mean by $`1/\delta`$. Thus its mean is $`t`$ and its variance is $`t^2+t/\delta`$ by Section 2. The independent final step gives mean $`1+t`$ and variance $`1+t^2+t/\delta`$. Hence $`N_L=N_S=1`$ and $`\alpha=1/(2\delta)`$. The graph has $`c_0=1,c_1=2`$ so both identities are robust under independent rate changes, including changing the two excursion rates separately.

### Realization at unrestricted size

Fix $`v,w>0`$, $`\gamma>-\min(1,\sqrt{vw})`$ and mean $`1+t`$. We construct a single-start graph with the two robust laws and these parameters at a chosen assignment. The construction has three successive parts. Here $`r`$ denotes a stage count.

First prepare finitely supported nonnegative random variables $`U,V`$ of means one, variances $`v,w`$ and covariance $`-\min(1,\sqrt{vw})`$. If $`vw\ge1`$, take disjoint events of probabilities $`1/(1+v)`$ and $`1/(1+w)`$, with variables their respective indicators divided by their probabilities. If $`vw<1`$, choose $`p`$ between $`w/(1+w)`$ and $`1/(1+v)`$, and let $`Z`$ be a centered Bernoulli of success probability $`p`$ divided by its standard deviation. Set $`U=1+\sqrt v Z`$, $`V=1-\sqrt w Z`$. The two inequalities on $`p`$ ensure nonnegativity.

**1. Route selection.** Spend an exponential time of mean $`\varepsilon`$ choosing a route with these joint atom probabilities by competing constant rates. Choice and holding time are independent.

**2. Waiting on a route.** On the route use $`r`$ equal exponential stages of total mean $`U'`$ and then $`r`$ equal label-one stages of total mean $`t V'`$. Set $`a=1-\varepsilon`$ and
```math
 U'=a+\lambda_v(U-1),\qquad
 \lambda_v=\sqrt{\frac{v-\varepsilon^2-a^2/r}{v(1+1/r)}} ,
```
and define $`V'`$ using $`V,w`$ in place of $`U,v`$. Take $`\varepsilon=r^{-2}`$ and $`r`$ sufficiently large. Then $`0<\lambda_v,\lambda_w<a`$ since $`v(1-a^2)<\varepsilon^2+(1+v)a^2/r`$ eventually, and likewise for $`w`$. Both means are positive. Conditional on the route the two sets of stages are independent. Their variance coefficients are $`\lambda_v^2 v+(a^2+\lambda_v^2 v)/r=v-\varepsilon^2`$ and $`w-\varepsilon^2`$ by total variance. Their mixed coefficient in half the variance is $`\gamma_0=\lambda_v\lambda_w\operatorname{Cov}(U,V)`$, strictly below the prescribed $`\gamma`$ for sufficiently large $`r`$.

**3. Excursion.** In the final state release at rate $`\lambda x`$ or take a constant-rate excursion at rate $`\eta`$ to one state that returns at rate $`\delta`$. Its mean is $`(1+\eta/\delta)t/\lambda`$ and its variance is the square of that mean plus $`2\eta t/(\lambda\delta^2)`$. Indeed the occupations are $`t/\lambda,\eta t/(\lambda\delta)`$ and the remaining mean on excursion exceeds the starting mean by $`1/\delta`$. Set $`\lambda=2/\varepsilon`$, $`\eta=\delta=\varepsilon/(2(\gamma-\gamma_0))`$. This gives mean $`\varepsilon t`$ and adds exactly $`\gamma-\gamma_0`$ to the mixed coefficient in half the variance.

The totals have the prescribed coefficients. Robustness follows because, for all rate changes, the route choice is concentration-independent, the stages have their indicated rate labels, and the last module has the displayed formulas for all rates. The last module resets to the initial selector on product. Different positive $`A,B`$ can also be obtained by rescaling the constant-stage times and the label-one-stage times separately, equivalently replacing $`T(x)`$ by $`A T(Ax/B)`$.

For a random initial state and $`\gamma=-1`$, strict positivity requires $`vw>1`$. Choose a large integer $`r`$ so $`(1+1/r)/(1+v)+(1+1/r)/(1+w)<1`$. Choose complementary probabilities $`p,1-p`$ larger than the two respective terms. On the first branch use only constant stages of total mean $`1/p`$ and conditional squared coefficient of variation $`p(1+v)-1>0`$. On the second use only label-one stages of total mean $`t/(1-p)`$ and conditional squared coefficient $`(1-p)(1+w)-1>0`$. This gives the two desired second-moment endpoints and no mixed raw term. Any positive squared coefficient $`b\le1`$ can be realized by a series of equal-rate stages when $`b=1/j`$, or by continuously varying one stage's mean share from $`1/j`$ toward one with the rest sharing equally, taking $`1/j<b<1`$. For $`b>1`$ use a random initial mixture of two exponential means with mean one and variance $`(b-1)/2`$ across the mixture, followed by overall scaling. For example use points $`1/2,b`$ with the probabilities giving mean one. This completes the range claim. Equality at $`-1`$ uses branches of different types, allowed in the stated abstract graph.

## 9. Internal detailed balance at zero product

Here is an explicit thermodynamic variant with fixed restart law. Pair all nonrelease edges with their reverses. Give each state an integer substrate number $`h_i`$ and each undirected internal pair a degree $`d_e`$ with
```math
 d_e=h_i+\ell_{ij}=h_j+\ell_{ji}.
```
For a release from $`i`$ to the cemetery put $`d_e=h_i+\ell_e`$. Use positive state factors $`w_i`$ and independent positive conductances $`g_e`$, with directed rates $`g_e x^{d_e}/(w_i x^{h_i})`$ from tail $`i`$. This is internal detailed balance with weights $`w_i x^{h_i}`$ for every $`x`$, with all consistent prefactors free. Conversely the pairwise balance equations for those weights give exactly this parametrization. A common shift makes all heights nonnegative without affecting any rate. In the usual one-substrate model free states have height zero, bound states height one, binding has label one and dissociation label zero. For releases of degree one resetting to free states, the reverse of the branch to $`j`$ can have rate $`g_e(p_e)_j[P]/(K w_j)`$ at product concentration $`[P]`$. Pairwise equilibrium then holds at $`[P]=Kx`$ and only the forward branches remain at zero product. More generally the same formula works when $`d_e=h_j+1`$. Additional algebraic restrictions on constants require their own quantifier. This section concerns all the displayed positive parameters.

Regard releases as undirected edges to ground $`0`$ for conductance calculations only. Write $`W=\operatorname{diag}(w_i x^{h_i})`$,
```math
 L=WM=\sum_e g_e x^{d_e} b_e b_e^T,\qquad
 V=L^{-1}\rho^T,\qquad u_i=w_i x^{h_i} V_i .
```
Here $`b_e`$ is a signed incidence column with ground coordinate omitted. The grounded graph is connected by the reachability assumption, so $`L`$ is positive definite. The orientation of $`b_e`$ is immaterial. Set $`V_0=0`$.

Call an edge active if it lies on a simple undirected path from a support vertex to ground. Use just the active edges and their endpoints as a smaller grounded graph. For any vertex outside it choose a path to it stopping upon entry, and denote that entry by $`a(i)`$. For vertices in it set $`a(i)=i`$.

**Reversible mean test.** All spanning trees of the active graph must have the same sum of degrees $`d_e`$. Subject to that condition, compute the voltages on the active graph at all $`g_e=1`$, with any strictly positive restart masses on the given support. Require every $`x^{h_i}V_{a(i)}`$ to have powers of $`t`$ only in $`[0,p]`$. These two tests are necessary and sufficient for a robust polynomial mean of degree at most $`p`$ under internal detailed balance.

To prove this, orient nonzero currents by decreasing potential. Any such edge can be extended backwards to a source with positive injection and forwards to ground. Indeed a tail with outgoing current and no injection needs incoming current, while incoming current at a nonground vertex forces outgoing current. Strict decrease prevents repetition. Thus inactive edges always have zero drop. In particular $`V_i=V_{a(i)}`$, and the active voltages solve the smaller system with the same injections. Conversely on an active edge the drop is nonzero for some conductances at $`x=1`$. Extend its witnessing path to a spanning tree and send all other conductances to zero. The current on the edge in this tree equals, up to sign, the total injection on the side separated from ground, which is positive. The limit matrix is invertible. This argument works in the smaller graph too.

Varying each $`w_i`$ isolates $`x^{h_i} V_i`$ in the mean. Robustness therefore makes each voltage Laurent. Write $`L_a`$ for the active matrix. For an active edge, the drop times $`\det L_a`$ is independent of its own conductance. Indeed in the update $`L_a\mapsto L_a+s b_e b_e^T`$ the determinant gains a factor $`1+s b_e^T L_a^{-1} b_e`$ and the drop is divided by that factor. These identities follow by taking the determinant of the rank-one update after factoring $`L_a`$ and by multiplication of the updated equation. For a dense set of the other conductances the numerator is nonzero already at $`x=1`$ by the tree limit and polynomiality. The divisor argument of Section 2 forces the normalized determinant to be independent of this conductance there, hence everywhere by continuity. Applying the argument for every active edge forces one tree degree by tree isolation. The undirected tree formula follows directly from Section 2 with rates $`g_e x^{d_e}`$ in both directions, since each tree has one orientation to ground. The same positive forest formula shows that supports of all voltages are read exactly at unit conductances and positive masses on the given support, proving the test. It also gives nonnegative coefficients for the occupations. Equivalently, equal tree sums mean that on each undirected cycle all degrees are equal. To see necessity, extend the cycle minus an edge to a tree and exchange the omitted edge for any other cycle edge. For sufficiency, insert a desired edge of a desired tree and remove a cycle edge outside that tree, iterating until the trees coincide.

**Reversible noise test.** For joint robust mean of degree one or less and Eq. 23 the same criterion $`c_0+c_1=n`$ is necessary and sufficient **on the full pruned graph**. Sufficiency holds by Section 4. For necessity the coefficient of $`w_i^2`$ in $`\mathbb{E} T^2/2`$ is
```math
 x^{2h_i} V_i (L^{-1})_{ii}.
```
It is Laurent by interpolation. The full determinant normalized by its value at $`x=1`$ is independent of each active conductance by the same drop argument on the full graph. For an inactive edge with incidence $`b`$, fix all other parameters and a reference conductance $`g_0`$. The voltages are unchanged as $`g`$ varies since $`b^T V=0`$. Write $`L_0,L_g`$ for the two grounded matrices. Choose $`i`$ such that $`(L_0^{-1}b)_i`$ is nonzero at $`x=1`$, possible by invertibility. Also $`V_i>0`$ by reachability. The rank-one update gives
```math
 V_i\big[(L_g^{-1})_{ii}-(L_0^{-1})_{ii}\big]
 =-(g-g_0)x^{d_e} V_i ((L_0^{-1}b)_i)^2
 \frac{\det L_0}{\det L_g}.
```
The left side is Laurent. For $`g\ne g_0`$, dividing by $`g-g_0`$ and clearing the fixed denominators on the right bounds the monic part of $`\det L_g`$ away from $`x=0`$ to divisors of a single nonzero polynomial. Continuity, including at $`g_0`$, gives independence as before. Thus the full determinant has one degree. So does $`\det M=\det L/\det W`$. Section 3 now applies at any assignment and implies the component equality. For a robust mean of higher degree $`p`$, the same determinant necessity holds for a robust degree-$`2p`$ second moment. Once the full determinant is homogeneous the two-forest test of Section 6 applies unchanged, since all rates are positive.

The distinction between full and active graphs matters for the mean. In particular, a reversible region attached at a single vertex and carrying no injection or release has zero voltage drops, regardless of its internal cycles. The killed time from within it still enters the noise. Section 5 already demonstrates failure of the robust noise implication with physically consistent reversible pairs.

## 10. Decision costs

Let $`m_e`$ denote the number of edges. All graph tests here are finite. The following bounds give concrete alternatives to listing trees.

* Test joint robust Michaelis–Menten form and Eq. 23 in $`O(n+m_e)`$ graph operations after reachability pruning, by two strongly connected component decompositions and marking exits (for instance by the two-pass depth-first algorithm). For clarity, collapsing components gives a DAG. On each intercomponent edge, the maximum first-pass finishing time of its tail component exceeds that of its head component, since the first discovered of the two either reaches the other or finishes before it is discovered if discovered on the head side. Decreasing finishing time on the reversed graph therefore extracts one still-unseen source component of the original DAG at a time. A graph search scans each vertex and edge only a constant number of times. If positive $`A,B`$ are required in addition, test their occurrences by the mean procedure below.
* To test the mean alone under independent rates, take all rate constants one and replace $`\rho`$ by the indicator row of its support for computing degrees. Compute $`D`$, $`\rho F\mathbf{1}`$ and optionally $`\rho F^2\mathbf{1}`$ at $`2n+1`$ distinct positive integer arguments. Interpolation is exact since their degrees in $`x`$ are at most $`n,n-1,2n-2`$. Unit constants recover the entire supports because every contribution is positive. The single-degree requirement on $`D`$ is essential **before** taking exponent differences. Elimination and Newton interpolation cost $`O(n^4+n m_e)`$ arithmetic operations, even allowing a fresh matrix build at each argument. Higher moments for fixed $`q`$ have the same order using $`qn+1`$ samples and repeated matrix-vector products. The [decision program](checks/decide.py) uses the slower forward-set component count, also within this bound. In the stationary variant, compute the $`n`$ continuing cofactors and the killed inverse at each point with positive rational split probabilities of the required supports. The polynomial sums $`Z,\sum T_i,\sum T_i F_{ij}`$ (summed also over $`j`$ in the last expression) have degrees at most $`n,n-1,2n-2`$. The straightforward bound is $`O(n^5+n m_e)`$ with split branches counted as edges.
* These bounds count exact arithmetic. For the unit test at arguments through $`2n+1`$, entries have size $`O((m_e+1)(n+1))`$. Minors have bit length $`O(n\log((m_e+2)(n+2)))`$ by determinant expansion. Elimination can use ratios of minors (by the determinant formula for a Schur complement) or fraction-free elimination. Fixed-order products add at most polynomially many bits. Forward differences increase bit length by at most the interpolation order, and factorial denominators and products of linear factors in the Newton basis add $`O(n\log(n+2))`$ bits for fixed order using a common factorial denominator. Thus polynomial bit time suffices. Rational splits can be chosen uniform on each support, with polynomial cost after clearing denominators.
* For Section 9, activity of an undirected edge $`ab`$ can be tested for each source $`s`$ by deleting the edge and testing for two vertex-disjoint paths joining $`\{s,0\}`$ to $`\{a,b\}`$ in either matching, allowing a zero-length path for a common endpoint. This is exactly the two pieces of a simple path using the edge. Split each vertex into an in and out copy with unit capacity between them, direct adjacency arcs both ways from out to in, connect a new source to the two starts and the two ends to a new sink with unit capacities. Search for two unit augmentations using reverse arcs to undo earlier choices. If blocked, the reachable residual cut has capacity equal to the current flow by saturation outwards and zero return flow. A success decomposes into two disjoint paths by integrality, after removing cycles. Thus $`O(n m_e(n+m_e))`$ operations suffice for activity. Within each connected internal component shift the minimum height to zero. Height differences across an edge are at most one, so all degrees are $`O(n)`$. For the fixed-reset test with several disconnected internal components the same shift can be made separately since it scales both $`W`$ and $`L`$ on that block and leaves $`M`$ unchanged. The grounded tree and cofactor degrees are $`O(n^2)`$. Interpolate those and the weighted sum of the lifted voltage numerators by $`O(n^2)`$ evaluations, costing $`O(n^5+n^2 m_e)`$ arithmetic operations including quadratic interpolation in the degree. As above, bit sizes stay polynomial.

**Other rational specifications.** For example one may impose the thermodynamic parametrization on the stationary reset model of Section 7. Alternatively start from prescribed $`\rho_{\mathrm{init}}`$ and observe just interval $`j+1`$. In either case the mean and second raw moment are explicit rational functions by the matrix formulas. The following fallback decides both universal identities given independent positive variables for the parametrization and rational fixed data. For a rational quantity $`H=P/Q`$ with denominator nonzero on the positive orthant, interpolate a polynomial of degree $`b`$ in $`t`$ at $`b+1`$ fixed distinct positive rational $`t`$ values from $`H`$. Subtract from $`H`$ and multiply by all denominators, including the one at variable $`t`$. Negative powers are cleared by monomials. The result vanishes identically exactly when the degree bound holds for every assignment. Test the mean first with $`b=p`$, then the second moment with $`b=2p`$. This test also works for specified sparse integer powers using interpolation and coefficient checks. For example, after forming ordinary polynomials $`P,Q`$ of total degree at most $`D'`$ in $`t`$ and $`s`$ free parameters, a total degree bound on the cleared difference is $`(b+2)D'+b`$. A positive integer grid of side one more than this bound in each variable suffices by repeated univariate root counting. With $`L'`$ arithmetic operations to evaluate $`P,Q`$, this costs $`O(((b+2)D'+b+1)^{s+1}(b+1)(L'+b+1))`$ arithmetic operations using direct Lagrange evaluation. Degree bounds and evaluation circuits can be obtained by recursively clearing denominators in the given expressions, using determinants by expansion if needed. This last procedure need not be efficient. It presumes the specified model is well-defined for all positive assignments.

## 11. How far the noise can depart from Eq. 23

There is also a sharp extent to the possible extra powers, independent of graph size. Assume the fixed-law hypotheses of Section 1 and a robust mean polynomial of degree at most $`p\ge1`$ in $`t`$. At every order $`q\ge1`$ the raw moment is Laurent in $`t`$ with powers in
```math
 [-p(q-1),\quad pq+q-1].
```
In particular for $`p=1`$, $`x^2\operatorname{Var}(T)`$ can have only powers $`-1,0,1,2,3`$ in $`x`$. Only the two extreme coefficients can obstruct Eq. 23, and each is nonnegative.

For the bound at high $`x`$, each occupation is at least a positive constant times $`x^{-p}`$ by Section 2. If some remaining means grow faster than $`x^p`$, take precisely those states for $`S`$ in Section 3. Their minimum is at least of order $`x^{p+1}`$ while the complement is $`O(x^p)`$. Entering mass is at least of order $`x^{-p}`$. The cut identity forces $`\sum_S u_i`$ at least of order $`x`$, contradicting $`m=O(1)`$. At large $`t`$ all occupations are bounded below by positive constants. If some remaining means grow faster than $`t^{p+1}`$, the same cut gives inflow at least of order $`1/t`$ and gap at least of order $`t^{p+2}`$, contradicting $`m=O(t^p)`$. Now $`\rho G^q\mathbf{1}\le m(\max_i h_i)^{q-1}`$ by nonnegativity. The claimed powers follow from Section 6.

Both bounds are attained. Use unit constants in the following two constructions. Each occupation relation along a single edge at unit constants acquires just a positive multiplier under arbitrary rates, or the displayed cut equation acquires positive coefficients. Thus the indicated mean degrees are robust.

* For large $`x`$, start at $`s`$ releasing at rate $`x`$. Attach a path of $`p-1`$ edges away from $`s`$ of rate one with reverse rates $`x`$, ending at $`b`$ (possibly $`s`$). From $`b`$ add one more edge to $`a`$ with both rates one. Continue with $`p`$ edges away from $`a`$ of rate $`x`$ with reverse rates one, ending at $`j`$. Occupations start at $`t`$ at $`s`$ and multiply by forward over reverse rate on each edge by zero net flow. Thus $`u_a=t^p`$, $`u_j=1`$, and all powers lie in $`[0,p]`$. Starting instead at $`j`$, expected inflow to $`b`$ from $`a`$ exceeds flow back by one, so $`G_{ja}\ge1`$, and on the last $`p`$ edges the occupations in the outward direction satisfy $`G_{j,\text{next}}=1+xG_{j,\text{previous}}`$. Thus $`G_{jj}\ge x^p`$.
* For large $`t`$, start at $`s`$ releasing at rate one. Enter a branch at $`b`$ at rate $`x`$. From $`b`$ take $`p+1`$ successive rate-$`x`$ advances back to $`s`$, with rate-one resets to $`b`$ from every intermediate vertex. Here $`u_s=1`$, and branch occupations are $`x`$ times the occupations in the chain of Section 6 with $`p+1`$ stages by net injection $`x`$ at $`b`$. Thus the highest power in $`u_b`$ is $`t^p`$, and none is negative. When starting at $`b`$, the initial passage to $`s`$ alone gives expected occupation at $`b`$ at least $`t^{p+1}`$ by the same recurrence.

Using only the diagonal repetition term $`u_jG_{jj}^{q-1}`$ or $`u_bG_{bb}^{q-1}`$ proves attainment. A series connection as in Section 6 attains both bounds in one graph, since each stage time is nonnegative. For example at $`p=1`$ the two stages in series give
```math
 x^2\operatorname{Var}(T)=2x^3+16x^2+18x+13+2/x.
```
The [referee calculation](audit-opus/cross_own.py) also evaluates this example.
