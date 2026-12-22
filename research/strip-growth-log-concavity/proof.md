# Log-concavity and log-convexity in the width of free square strips

## 1. Theorem

Write $`P_n`$ for the path on $`n`$ vertices. Throughout, $`x\ge1`$, $`y\ge0`$ are real,
$`q=(x-1)(y-1)`$, and
```math
 A_{w,m}=T(P_w\square P_m;x,y),\qquad
 L_w=\lim_{m\to\infty} A_{w,m}^{1/m},\qquad
 \alpha=\lim_{\min(w,m)\to\infty} A_{w,m}^{1/(wm)} .
```
Thus $`L_w`$ is per added column and $`\alpha`$ is per vertex. Logs are natural.

**Theorem 1.** These limits exist and for every $`w\ge2`$,
```math
 \mathrm{sign}\log\frac{L_w^2}{L_{w-1}L_{w+1}}
 =\mathrm{sign}(1-q).
```
When $`q<1`$, put $`b=x+x^2+x^3+y`$. Then for $`m\ge2`$,
```math
 \log\frac{A_{w,m}^2}{A_{w-1,m}A_{w+1,m}}
 \ \ge\ (m-2)\frac{(1-q)x^{2w-1}(1+x)}{b^{2w}}.\qquad\text{(1)}
```
For $`q<1,m=2`$ the finite log difference is positive if $`y>0`$ and zero if $`y=0`$. For $`m=1`$ the finite log difference is zero. For $`q>1`$ it is strictly negative for every $`m\ge2`$. For $`q=1`$ it vanishes.

In particular, for $`N(G)=T(G;1,0)`$, with the notation $`\lambda_w=L_w`$,
```math
 \log\frac{\lambda_w^2}{\lambda_{w-1}\lambda_{w+1}}\ge 2/9^w.
```
Every $`\lambda_{w+1}/\lambda_w`$ strictly exceeds the bulk rate. This proves the trend for one prescribed source considered in [Chang and Shrock, Table V and §IV](https://arxiv.org/abs/1810.07357). The same direction holds at $`(2,0)`$ for all acyclic orientations, $`(1,1)`$ for spanning trees, $`(2,1)`$ for spanning forests and $`(1,2)`$ for connected spanning subgraphs. The point $`(3,2)`$ gives a strict counterexample to universal log-concavity, at **every** width. No numerical computation is needed for these statements.

The proof below also gives a set inequality for arbitrary wired graphs (Theorem 2), a representation by nonnegative coefficients for all rectangular sizes, and the reverse sign on more general products.

### Preliminaries

For a graph $`G=(V,E)`$ let $`k(F)`$ count components of $`(V,F)`$, including isolated vertices. Our convention is
```math
 T_G(X,Y)=\sum_{F\subseteq E}(X-1)^{k(F)-k(E)}
 (Y-1)^{|F|-|V|+k(F)}.
```
Splitting by one edge gives the deletion plus contraction rule on ordinary edges, a factor $`X`$ for contracting a bridge and a factor $`Y`$ for deleting a loop. Disjoint unions multiply. In particular the coefficients are nonnegative. For connected loopless $`G`$, $`T_G(x,y)\ge x^{|V|-1}`$ by retaining a spanning tree and deleting all other edges one by one.

The interpretation of $`T_G(1,0)`$ as a one-source count is due to [Greene and Zaslavsky](https://doi.org/10.1090/S0002-9947-1983-0712251-1). Here is a short proof by source splitting. Induct on edges for the one-source count with any fixed source in a connected graph. With more than one vertex and no loops, choose an edge incident to that source. Deleting that outgoing edge leaves either just that source or both endpoints as sources. The former case counts the deletion with the same prescribed source and is impossible for a bridge. The latter case corresponds to contracting the edge and requiring the merged vertex to be the only source. Splitting that source and restoring the edge directed out of the original source is reversible. Merging two sources cannot create a directed cycle, and restoring an edge from a source cannot create one either. If there is a parallel edge the two-source alternative is impossible and contraction creates a loop. Loops give zero, and an isolated single vertex gives one. This is exactly deletion-contraction at $`(1,0)`$, with just contraction on bridges. Induction proves the claim for each choice of source. The interpretation for all acyclic orientations follows by deletion and counting the extra extension when the endpoints are incomparable, which is equivalent to contraction. The tree, forest and connected spanning subgraph evaluations follow directly from the subset sum.

For any connected plane graph, $`T_G(x,y)=T_{G^*}(y,x)`$. Indeed complementary dual edges to $`F`$ connect faces in each region of $`(V,F)`$, so their component count is $`1+|F|-|V|+k(F)`$ by Euler's formula. This interchanges the two exponents. Bridges in $`G`$ become loops in $`G^*`$.

The logs of $`A`$ are superadditive in either dimension. Across a cut retain one joining edge, giving the product times $`x`$, then restore the other edges using deletion and nonnegativity. The logs are nonnegative and bounded by $`C(x,y)wm`$ by the defining sum with absolute values. In one dimension, packing copies of any fixed length and discarding the nonnegative remainder proves convergence of the normalized logs to their supremum. In two dimensions use $`\lfloor w/u\rfloor\lfloor m/v\rfloor`$ copies of each $`u`$ by $`v`$ rectangle. Thus $`\log\alpha=\sup_w(\log L_w)/w=\lim_w(\log L_w)/w`$, the last equality also by superadditivity. Once the ratios are monotone their log limit equals this Cesàro limit by telescoping. Strict monotonicity gives strict bounds in the corresponding direction.

## 2. A packing identity with the exterior wired

Let $`D`$ be a finite connected loopless multigraph with a distinguished vertex $`o`$ and other vertices $`V`$. For $`S\subseteq V`$, identify everything outside $`S`$ with $`o`$, dropping all edges entirely outside $`S`$. Call the resulting graph $`D_S`$. Write $`d_i`$ for the original degree at $`i`$ and $`e(S)`$ for the number of edges entirely in $`S`$, with multiplicities. Denote
```math
 F(S)=x^{e(S)} T_{D_S}(y,x),\qquad
 b_i=[d_i]_x+y-1,\quad [d]_x=1+x+\cdots+x^{d-1}.
```
A piece $`B`$ is a connected nonempty edge set in $`D[V]`$ together with its incident vertices, of order $`k\ge2`$ and size $`\ell`$. Distinguish actual edge sets even on the same vertices. Assign it weight
```math
 W_B=
 \begin{cases}
 (q-1)(x-1)^{k-2}y^{k-1}, &\ell=k-1,\\
 (q-1)(x-1)^{\ell-k}x^{k-1}
 T_B\big((x-1)y/x,1+x\big), &\ell\ge k .
 \end{cases}\qquad\text{(2)}
```
Zeroth powers equal one, including at zero. Then
```math
 F(S)=\sum_{\mathcal P}
 \prod_{B\in\mathcal P} W_B
 \prod_{i\in S\setminus\bigcup_{B\in\mathcal P}V(B)} b_i,\qquad\text{(3)}
```
over all collections of pairwise vertex-disjoint pieces in $`S`$, including the empty collection. In particular, the weights do not depend on the size or boundary shape of $`S`$.

**Proof.** Put $`v=x-1>0`$ for now. First take an integer $`q\ge2`$ and put $`y=1+q/v`$. Assign spins with $`q`$ possible colors to $`D_S`$, fixing $`o`$ to color zero, and give each edge the factor $`1+v{\bf1}_{\rm same}`$. Expanding over edges, the sum is
```math
 \sum_{A\subseteq E(D_S)}q^{k(A)-1}v^{|A|}=v^{|S|}T_{D_S}(y,x).
```
Start instead with the all-zero weight $`x^{|E(D_S)|}`$. At each vertex $`i`$ changed to a nonzero color, include $`x^{-d_i}`$. An edge with one changed endpoint then has its correct factor 1. For an edge with two changed endpoints the current factor is $`1/x`$, so include also
```math
 x(1+v{\bf1}_{\rm same})=1+v(1+x{\bf1}_{\rm same}).
```
Expand this last product. On each connected component $`B`$ of selected edges the color sum, including the $`v`$ factors, is
```math
 v^\ell\sum_{A\subseteq E(B)}(q-1)^{k_B(A)}x^{|A|}
 =v^\ell(q-1)x^{k-1} T_B(1+(q-1)/x,1+x),
```
by the subset definition on the $`k`$ vertices of $`B`$. Colors on different components sum independently. A vertex untouched by selected edges may be unchanged or have any of the $`q-1`$ nonzero colors.

Multiply the spin sum by $`x^{e(S)}v^{-|S|}`$. Since $`|E(D_S)|+e(S)=\sum_{i\in S}d_i`$, each vertex now brings $`x^{d_i}/v`$, canceling its $`x^{-d_i}`$ if changed. An untouched vertex contributes $`(x^{d_i}+q-1)/v=b_i`$. Each piece contributes the displayed component sum divided by $`v^k`$. Use $`1+(q-1)/x=vy/x`$ and $`T_B(X,Y)=X^{k-1}`$ on trees to obtain (2).

For fixed $`x>1`$ both sides are polynomials in $`y`$, equal at infinitely many values, hence equal for every real $`y`$. The tree expression in (2) already incorporates the cancellation of $`1/v`$. All displayed weights are continuous at $`x=1`$ with $`y`$ fixed, proving (3) there too. $`\square`$

**The special point.** At $`x=1`$, among trees only a single edge can contribute, with weight $`-y`$. Among other pieces only unicyclic graphs can contribute. A tree attached to the cycle gives a bridge and hence zero at $`T_B(0,2)`$. A cycle, including a parallel pair, gives $`T_B(0,2)=2`$ by deletion and contraction. Thus at $`(1,0)`$ the surviving pieces are exactly simple cycles, each of weight $`-2`$, and $`b_i=d_i-1`$. For the square grid, the weak dual on bounded faces is a grid one vertex shorter in each direction and $`b_i=3`$ even on its boundary. For instance $`A_{3,3}=3^4-2=79`$.

## 3. Why all the logarithmic corrections have one sign

The following lemma is essentially known. With the pieces as particles and a hard core between pieces that meet, it follows from the alternating-sign property of the repulsive lattice gas (Groeneveld; [Scott and Sokal](https://arxiv.org/abs/cond-mat/0309352), Proposition 2.8, Theorem 2.10, Corollary 2.27 and eq. (2.78)). The lower bound $`c_U\ge a_U`$ corresponds to keeping only the first-order terms of their expansion. We include a short proof using only finite set functions. It also accounts for strictness in the strip limit.

**Packing lemma.** On a finite ground set $`V`$, assign pieces with supports $`U\subseteq V`$, $`|U|\ge2`$, weights $`-a_U`$ with $`a_U\ge0`$, combining weights on the same support. Let $`Z(S)`$ sum products of weights over disjoint packings inside $`S`$, unused vertices having weight one. Suppose $`Z(S)>0`$ for every $`S\subseteq V`$. There are unique numbers $`c_U`$ with
```math
 -\log Z(S)=\sum_{U\subseteq S}c_U .
```
They vanish on sets of size less than two, and $`c_U\ge a_U`$ otherwise.

**Proof.** On subsets of a finite $`W`$, call a function positive in the subset basis if it is a nonnegative linear combination of $`h_J(S)={\bf1}_{J\subseteq S}`$ for $`J\subseteq W`$. Expansions in this basis are unique, with coefficients obtained recursively in increasing order of size by subtracting all proper-subset coefficients from the value at each set. Thus the class is closed under pointwise limits. It is closed under sums and products since $`h_I h_J=h_{I\cup J}`$. Restriction to fewer available vertices, ignoring vertices and replacing $`S`$ by $`S\setminus K`$ preserve this property, as is seen on each $`h_J`$.

For $`i\notin W`$ and $`S\subseteq W`$ define
```math
 r_i(S)=Z(S\cup\{i\})/Z(S).
```
We prove by induction on $`|W|`$ that $`1-r_i`$ has nonnegative coefficients there. Partitioning the packings by the piece using $`i`$ gives
```math
 1-r_i(S)=\sum_{\substack{i\in U\subseteq W\cup\{i\}\\ |U|\ge2}}
 a_U h_{U\setminus\{i\}}(S)\,
 \frac{Z(S\setminus U)}{Z(S)}.\qquad\text{(4)}
```
This is zero for $`W=\varnothing`$. Fix an ordering $`j_1,\ldots,j_t`$ of $`U\setminus\{i\}`$. On sets containing all those vertices the last ratio telescopes as
```math
 \prod_{p=1}^t
 \frac{1}{r_{j_p}(S\setminus\{j_1,\ldots,j_p\})}.
```
On other sets the product can still replace the ratio because of the zero indicator. Each factor uses a smaller available set, excluding at least $`j_p`$. By induction $`u=1-r_{j_p}`$ there has nonnegative coefficients and $`0\le u<1`$ by positivity of $`Z`$. Hence $`1/(1-u)=\sum_{n\ge0}u^n`$ has nonnegative coefficients and constant term one. This proves the induction and shows the coefficient of $`h_{U\setminus\{i\}}`$ is at least $`a_U`$ in $`1-r_i`$. The same lower bound holds in $`-\log r_i`$ by the series $`\sum_{n\ge1}(1-r_i)^n/n`$. Only pointwise limits of convergent scalar series on finite domains were taken.

In the unique expansion of $`-\log Z`$, the coefficient $`c_U`$ for $`i\in U`$ equals the coefficient of $`h_{U\setminus\{i\}}`$ in $`-\log r_i`$ on $`W=V\setminus\{i\}`$, by subtraction. The empty and singleton values of $`-\log Z`$ are zero. This proves the lemma. $`\square`$

**Theorem 2 (wired graph inequality).** Suppose $`q\le1`$. In §2 assume $`D`$ is bridgeless if $`y=0`$. Then
```math
 \log T_{D_S}(y,x)=\sum_{i\in S}\log b_i-\sum_{\substack{U\subseteq S\\ |U|\ge2}}\gamma_U ,
 \qquad
 \gamma_U\ge {\bf1}_{|U|=2}e(U)\log x+
 \sum_{B:\,V(B)=U}\frac{-W_B}{\prod_{i\in U}b_i}\ \ge0.\qquad\text{(5)}
```
In particular for sets $`I,J\subseteq V`$,
```math
 T_{D_I}(y,x)T_{D_J}(y,x)\ge
 T_{D_{I\cap J}}(y,x)T_{D_{I\cup J}}(y,x).
```
The log gap is exactly the sum of $`\gamma_U`$ inside $`I\cup J`$ meeting both $`I\setminus J`$ and $`J\setminus I`$.

**Proof.** The graphs $`D_S`$ are connected. A bridge there would give a cut of size one in $`D`$ by taking the side away from $`o`$. For $`y>0`$ the Tutte value is positive by the coefficient property. For $`y=0`$ a connected bridgeless graph can be contracted to a point through non-bridges, retaining all loops for the final loop factors $`x>0`$. Contraction cannot create a bridge by the same cut argument. Thus the term from this choice in deletion-contraction is positive. In particular the singleton values $`b_i`$ are positive. Every $`W_B\le0`$ by (2) and nonnegativity of Tutte coefficients at nonnegative arguments. Divide (3) by $`\prod_{i\in S} b_i`$ to apply the lemma with $`a_U=\sum_{V(B)=U}(-W_B)/\prod_{i\in U} b_i`$. Subtract $`e(S)\log x`$ when passing from $`F`$ back to $`T`$. Each edge supplies its contribution on its pair of endpoints. This proves (5), from which the inequality follows by cancellation. $`\square`$

At $`(1,1)`$ this inequality is the [Koteljanskii](https://doi.org/10.1090/trans2/027/01) (Hadamard–Fischer) inequality for principal minors of the reduced Laplacian.

The coefficients in (5) are local in the following precise sense. The coefficient for $`U`$ is determined by the induced multigraph on $`U`$ and the original degrees there. Indeed these determine (3) for every subset of $`U`$ and hence the coefficient by uniqueness. If the induced graph is disconnected the coefficient is zero because (3) factors across its components, and the logarithm is then a sum of functions on proper subsets.

## 4. Rectangles and their limits when $`q<1`$

Use face dimensions $`a=w-1`$, $`s=m-1`$ and put $`M(a,s)=A_{a+1,s+1}`$. For $`a,s\ge1`$ take the plane dual of the rectangle, distinguished vertex the unbounded face. The non-exterior vertices are the $`a`$ by $`s`$ array of squares with nearest-neighbor edges. Every vertex there has degree four, the missing neighbors being replaced by edges to the exterior. The dual is loopless and bridgeless (the primal has neither bridges nor loops). Any smaller rectangular subarray wired as in §2 has exactly the dual of the corresponding smaller rectangle. The constant $`b_i`$ of (5) is $`b`$ from §1.

For each $`i,j\ge1`$ let $`g_{ij}`$ be the sum of the coefficients $`\gamma_U`$ over subsets of the $`i`$ by $`j`$ face rectangle of size at least two whose smallest axis-aligned bounding rectangle is that whole rectangle. Locality makes the coefficients invariant under translation and independent of the surrounding size. In particular $`g_{ij}=g_{ji}\ge0`$. Counting translations in (5) yields, with $`t_+=\max(0,t)`$,
```math
 \log M(a,s)
 =as\log b-\sum_{i,j\ge1}(a-i+1)_+(s-j+1)_+\,g_{ij}.\qquad\text{(6)}
```
When $`a=0`$ or $`s=0`$ the actual value of $`M`$ is $`x^{a+s}`$ because the primal is a path. Thus (6) needs the additional term
```math
 {\bf1}_{a=0}s\log x+{\bf1}_{s=0}a\log x\qquad\text{(7)}
```
on the axes. This distinction also follows from the dual loops of a path.

For $`s=m-1\ge1`$, the second log difference in (1) is therefore exactly the expression below, since $`t\mapsto(t-i+1)_+`$ has unit discrete second difference at $`t=i-1`$ and zero elsewhere.
```math
 \sum_j (s-j+1)_+g_{wj}-{\bf1}_{w=2}s\log x.\qquad\text{(8)}
```
The pair term in (5) gives $`g_{21}\ge\log x`$, covering the subtraction even for $`w=2`$. For each $`w\ge2`$ the perimeter of a $`w`$ by $`2`$ array of faces is a cycle in the graph of faces, using all $`2w`$ vertices. Retain just this edge set in (5). The Tutte polynomial of a cycle of length $`k`$ is $`Y+\sum_{r=1}^{k-1}X^r`$ by deletion and contraction. Hence
```math
 g_{w2}\ge(1-q)x^{2w-1}(1+x)/b^{2w}.
```
This proves (1) including the case $`m=2`$. Divide by $`m`$ and pass to the limit for Theorem 1 in this region. The many translates along the length are essential to strictness.

For completeness consider the remaining strictness question at $`m=2`$. For $`t=w-1`$ the face graph is a path of order $`t`$. Write $`Z_t`$ for its normalized packing sum. Then $`A_{w,2}=b^t x^{1-t}Z_t`$ including $`t=0`$, with $`Z_0=Z_1=1`$. Every piece is an interval of $`j\ge2`$ vertices with normalized weight $`-p_j`$, where $`p_j=(1-q)(x-1)^{j-2}y^{j-1}/b^j`$. If $`y=0`$ these vanish. Otherwise $`p_2>0`$. By conditioning on the piece using the last vertex, $`d_t=Z_t/Z_{t-1}>0`$ satisfies
```math
 d_1=1,\qquad d_t=1-\sum_{j=2}^t\frac{p_j}{d_{t-1}\cdots d_{t-j+1}} .
```
Thus $`d_2<d_1`$. If the ratios have strictly decreased through $`d_t`$ for $`t\ge2`$, each old summand is at least as large at $`t+1`$ and the $`j=2`$ summand strictly increases. Hence $`d_{t+1}<d_t`$, as required.

For later use, define $`h_{ij}=g_{ij}`$ except that we subtract $`\log x`$ at $`(2,1)`$ and $`(1,2)`$. These numbers remain nonnegative. The identity
```math
 (a-1)_+s+a(s-1)_+=2as-a-s+{\bf1}_{a=0}s+{\bf1}_{s=0}a
```
incorporates the boundary terms of (7). In particular for **all** $`a,s\ge0`$,
```math
 \log M(a,s)=as\log(b/x^2)+(a+s)\log x
 -\sum_{i,j\ge1}(a-i+1)_+(s-j+1)_+\,h_{ij}.\qquad\text{(9)}
```
Dividing by $`as`$ and sending both variables to infinity gives
```math
 \log\alpha=\log(b/x^2)-\sum_{i,j\ge1} h_{ij}.\qquad\text{(10)}
```
Indeed each nonnegative multiplier after division increases to one, so the limit gives the full sum by first testing finite subsums. The left side has the stated limit because $`(a+1)(s+1)/(as)\to1`$. Finiteness follows from $`\alpha\ge1`$. Dividing (9) by $`s+1`$ and taking the length limit similarly gives, for $`n\ge1`$,
```math
 \log r_n:=\log(L_{n+1}/L_n)=\log(b/x^2)-\sum_{i\le n,j\ge1}h_{ij}.\qquad\text{(11)}
```

## 5. A stronger bulk bound from a finite square

Let $`q<1`$. Define
```math
 R_{a,s}=\frac{M(a,s)M(a-1,s-1)}{M(a-1,s)M(a,s-1)}
 \qquad(a,s\ge1).
```
Taking the mixed first difference of (9) gives
```math
 \log R_{a,s}=\log(b/x^2)-\sum_{i\le a,j\le s}h_{ij}.
```
Subtract the two strips in (11) and use symmetry and (10). The exact error is
```math
 \log\frac{r_a r_s}{R_{a,s}\alpha}=\sum_{i>a,j>s}h_{ij}>0.\qquad\text{(12)}
```
For strictness one may take the perimeter cycle of any rectangle of face dimensions $`i>a,j>s`$ with $`i,j\ge2`$ in (5). It need only meet all four sides. In particular $`\alpha< r_n^2/R_{n,n}\le r_n`$. Thus a bound obtained with a strip of fixed width can be sharpened with counts no larger than the corresponding square. In fact $`R_{n,n}>r_n`$ for $`n\ge2`$ since the difference of their logs includes $`h_{2,n+1}>0`$. Section 8 gives an exact example.

## 6. Equality and the reverse sign

Let $`q\ge1`$ so that $`x>1`$, $`z=y-1>0`$. For connected $`G`$ on $`n`$ vertices write
```math
 Z_G=\sum_{F\subseteq E}q^{k(F)}z^{|F|}=qz^{n-1}T_G(x,y).
```
If $`q=1`$ this is $`y^{|E|}`$ and the logs are affine in width for any product $`P_w\square H`$ with fixed connected $`H`$.

Suppose $`q>1`$. We give a quantitative argument, to ensure strictness after taking roots. For the law on subsets proportional to the summands of $`Z_G`$, the conditional probability of an edge being present with all others fixed is $`z/(1+z)`$ if its endpoints are already connected and $`z/(q+z)`$ otherwise. Both outcomes have probability at least
```math
 \epsilon=\min\{z/(q+z),1/(1+z)\}>0 .
```
This lower bound persists with only some other edges fixed by averaging. Increasing functions of the subset have nonnegative covariance. This is the [Fortuin–Kasteleyn–Ginibre](https://doi.org/10.1007/BF01651330) inequality for the random-cluster model with $`q\ge1`$. We include a proof for completeness. For any strictly positive finite binary law with increasing single-coordinate conditional probabilities, induct on the number of coordinates. Conditioning on the last bit preserves the hypothesis on the others. The likelihood ratio of their law at bit one to their law at bit zero is a positive constant times the conditional odds of that bit, hence increasing. The induction hypothesis at bit zero applied to this ratio and an increasing function of the remaining bits shows its expectation increases at bit one. Thus for increasing functions on all the bits the conditional means increase as well. Conditional covariances are nonnegative by induction and the covariance of the two means is nonnegative by the elementary two-point formula. This proves the assertion, including the one-bit base.

For distinct missing edges $`e,f`$ of $`G`$ write $`p_e(F)=q^{k(F+e)-k(F)}`$ and likewise $`p_f,p_{ef}`$ for adding $`f`$ or both edges. Each of $`p_e,p_f`$ is increasing and equals $`1`$ or $`1/q`$. Always $`p_{ef}\ge p_ep_f`$ since adding one edge cannot make connection harder. When both join the same two distinct components, the difference is $`(q-1)/q^2`$. Call that event $`E_{ef}`$. Expanding $`Z`$ in the two edges gives
```math
 \begin{aligned}
 \frac{Z_{G+e+f} Z_G}{Z_{G+e} Z_{G+f}}
 &=1+\frac{z^2(\mathbb E p_{ef}-\mathbb E p_e\,\mathbb E p_f)}
 {(1+z\mathbb E p_e)(1+z\mathbb E p_f)}\\
 &\ge 1+\frac{z^2(q-1)}{(1+z)^2q^2}\Pr(E_{ef}).
 \end{aligned}\qquad\text{(13)}
```

Take any finite connected simple $`H`$ of maximum degree $`\Delta`$ and the product $`P_{w+1}\square H`$. Begin with the middle $`w-1`$ layers and all vertices in the two outer layers, with their matching edges to the middle. The two lists of missing edges $`L,R`$ are the copies of $`E(H)`$ within those outer layers. Add arbitrary prefixes of the two lists. With $`e,f`$ the next edges, (13) applies to the resulting graph $`G`$. For each aligned pair, the copies of one edge $`uv`$ of $`H`$, force present both full paths along $`P_{w+1}`$ at $`u,v`$ and absent all other currently available edges incident to those paths. This suffices for $`E_{ef}`$ and specifies at most $`2(w+1)(\Delta+2)`$ edges. Its probability is at least $`\epsilon^{2(w+1)(\Delta+2)}`$ by successive conditioning.

Multiply (13) over the grid of all prefix lengths short of the two full lists. Interior factors telescope. All graphs are connected on the same vertex set, so the $`Z`$ prefactors cancel. A missing outer list leaves $`|V(H)|`$ pendant edges, each contributing $`x`$ to the Tutte polynomial, and these factors cancel too. With $`B_w=T(P_w\square H;x,y)`$ we obtain
```math
 \frac{B_{w+1} B_{w-1}}{B_w^2}\ge
 \left(1+\frac{z^2(q-1)}{(1+z)^2 q^2}
 \epsilon^{2(w+1)(\Delta+2)}\right)^{|E(H)|}.
```
Take $`H=P_m`$ with $`|E(H)|=m-1`$ and use $`\Delta\le2`$. This proves the reverse sign in Theorem 1, including after taking $`m`$-th roots. For example at $`(3,2)`$, $`L_{w-1}L_{w+1}/L_w^2\ge 1+3^{-8(w+1)}/16`$.

## 7. Scope beyond the square lattice

For $`q<1`$, Theorem 2 applies on any finite wired graph as specified there. One useful consequence for plane patches is the following. Take a connected plane graph without loops or bridges. Retain the union of the closed boundary edges of a chosen set of bounded faces, discarding isolated vertices. Suppose the retained graph is connected and its bounded faces are exactly those selected faces with their original boundaries. Its dual is then $`D_S`$ for the original dual $`D`$ distinguished at the exterior face. Indeed an edge with both incident faces selected is retained between those faces, one incident selected face makes an exterior edge in the dual, and edges without a selected face are absent. Hence (5) gives log-submodularity of the primal Tutte evaluations for any pair of selections whose intersection and union also satisfy the hypotheses. For the empty selection use value one. In particular this covers translated overlapping intervals of identical layers of faces with these properties. If a fixed negative-weight piece meeting the two exclusive ends occurs in linearly many distinct translates along the length with uniformly bounded degrees, (5) gives strict width curvature in the length limit whenever those rates exist. This criterion only requires the two exclusive ends to be met by the support, without any assumption that a transfer operator has a positive spectrum.

At the tree point there is also a direct result for **any** connected finite simple $`H`$ on $`h`$ vertices. Let $`0=\mu_1<\mu_2\le\cdots\le\mu_h`$ be its Laplacian spectrum (omit the positive list for $`h=1`$). Put $`\rho_i>1`$ such that $`\rho_i+\rho_i^{-1}=2+\mu_i`$ for $`i\ge2`$. Then
```math
 \tau(P_w\square H)=\tau(H)\prod_{i=2}^h
 \frac{\rho_i^w-\rho_i^{-w}}{\rho_i-\rho_i^{-1}} .
```
Indeed the product Laplacian is a Kronecker sum. The path eigenvalues are $`2-2\cos(\pi j/w)`$ for $`0\le j<w`$, by substitution of the vectors with coordinates $`\cos((s-\frac12)\pi j/w)`$ for $`1\le s\le w`$ (distinct eigenvalues). By the matrix-tree theorem the $`\mu_1`$ sector contributes the product of nonzero path eigenvalues $`w`$, canceling the width factor in the vertex count. The zero path mode among the remaining sectors gives $`\prod_{i\ge2}\mu_i/h=\tau(H)`$. The remaining product for $`\mu_i`$ is the monic polynomial in $`t=2+\mu_i`$ with roots $`2\cos(\pi j/w)`$, $`1\le j<w`$. It satisfies the recurrence $`p_{w+1}=t p_w-p_{w-1}`$, $`p_1=1,p_2=t`$, since the recurrence gives $`\sin(w\theta)/\sin\theta`$ at $`t=2\cos\theta`$ with precisely these roots. Solving at $`t>2`$ gives the displayed formula. Each factor satisfies $`p_w^2-p_{w-1}p_{w+1}=1`$ by direct multiplication. Thus the finite tree inequality is strict if $`h\ge2`$. Section 6 gives the reverse product result for $`q>1`$.

## 8. The one-source upper bound and verification

For $`x=1,y=0`$ take $`n=9`$ in (12). The [ratio certificate](../archimedean-lattice-orientation-bounds/ratios.py) from our earlier page on [orientation bounds for Archimedean lattices](../archimedean-lattice-orientation-bounds/README.md), with the [transfer justification, §§5 and 8](../archimedean-lattice-orientation-bounds/proof.md) there, gives
```math
 2.859326194195\le r_9=\lambda_{10}/\lambda_9<2.859326194196 .
```
Its checker uses positive vectors on reachable partition states and compares every component ratio in exact arithmetic. No sector selection is needed. The finite counts are

| Grid in vertices | $`T(1,0)`$ |
|---|---:|
| $`9\times9`$ | 514169895039181006013272826999 |
| $`9\times10`$ | 2511076974224099841742668435776663 |
| $`10\times10`$ | 35080317322412559931041187525714382193 |

Consequently, with $`A_{w,m}`$ now specialized to this point,
```math
 \alpha_0 <
 \left(\frac{2859326194196}{10^{12}}\right)^2
 \frac{A_{9,10}^2}{A_{9,9} A_{10,10}}
 < 2.858099204914 .
```
In particular this proves the printed square upper endpoint $`2.862213752`$ from [Chang and Shrock (5.10)](https://arxiv.org/abs/1810.07357), despite the actual $`r_7`$ being slightly larger than that decimal. Strict monotonicity alone starting at $`r_7`$ would not have justified rounding it down. This argument concerns the upper endpoint only.

**Remark (computed by the referee).** The same method applies to all acyclic orientations, the point $`(2,0)`$. There $`r_7=3.49392796085\ldots`$ lies just above the upper endpoint $`3.493927960`$ printed in Chang and Shrock (5.7), so monotonicity alone does not prove that endpoint. Inequality (12) with $`n=7`$ gives $`\alpha<3.4939245807`$, which does. This was computed exactly by the referee's code [extra.py](audit-opus/extra.py), using an enclosure of $`r_7`$ from [rates.py](audit-opus/rates.py). It is not part of `verify.sh`.

Two different integer calculations in [squares.py](squares.py) both give the table.

* On the face array, go row by row. At each vertex take either degree zero with factor 3 or degree two. The edges exposed on the cut occur in pairs, joined through the processed part by paths. The last slot of the state holds the horizontal cut edge and the other slots the vertical ones. Two new outgoing edges start a pair. One incoming edge continues its pair along either allowed exit. Two incoming edges splice the other ends of their paths or, if already paired, close a cycle with factor $`-2`$. Do not allow exits past the rectangle. These choices enumerate the unoriented cycle collections of (3) exactly once. Only an empty cut can finish.
* On the primal vertices, sum $`(-1)^{|F|}`$ over connected spanning edge sets $`F`$, then apply the factor $`(-1)^{wm-1}`$ by the Tutte subset definition. Go row by row, retaining the blocks of the partition into current connected components on the cut, each labeled by its least remaining position. A horizontal edge gives an unchanged partition or merges two blocks with a minus sign. If the endpoints coincide in the partition the terms cancel. At a vertical step, including the edge replaces the old vertex in its block by the new one, with a minus sign. Excluding it removes the old vertex and introduces the new one as a singleton. Discard this choice if the old block disappears, as nothing later can reach it. This tabulates exactly the signed subset sum by induction, finishing with just one block.

The arithmetic after the two counts uses rational comparisons. The all-width theorem and (12) are independent of these calculations. The script [check_identity.py](check_identity.py) also exercises (2)–(5) by direct subset sums on three graphs, including parallel edges, cycles joined by a bridge in the non-root graph, and a nonplanar example. It checks 1120 combinations of vertex subset and parameters. At $`q<1`$ it tests the signs of the logarithmic coefficients by multiplicative inclusion-exclusion with exact rational numbers.

### Formal scope

[Packing.lean](Packing.lean) with Lean 4.33.1 and Mathlib proves `Packing.packing_gap` for the explicit sum of products over pairwise disjoint pieces, assuming nonnegative magnitudes and positivity of the sum on all subsets of the ground set. These hypotheses follow here from (2)–(3) and the positivity argument in §3. The conclusion is the lower bound on the log gap by the sum of normalized weights of all pieces meeting both exclusive sides in the union. In detail, the Lean proof partitions the collections by a piece using a specified vertex to prove (4), then proves submodularity of $`\log Z(S)+\sum_{U\subseteq S}a_U`$ by induction. This is an alternative to the full subset basis proof and suffices for (1) by using the $`m-2`$ perimeter cycles and accounting for the pair term. The graph encoding, the packing identity, the stronger coefficient expansion, the strip application, the limits, §6 and the numerical computation are outside that formalization. See also [one-source.md](one-source.md) for a separate direct cancellation proof of the special identity.

## 9. Limits of the argument

The wired set inequality concerns deleting vertices into a common exterior with all their incident edges accounted for. The analogous assertion for arbitrary added primal edges fails even in a plane graph. With $`G=C_4`$ and $`e,f`$ the two diagonals, the one-source counts of $`G,G+e,G+f,G+e+f`$ are $`3,4,4,6`$ respectively. These follow by deletion-contraction or by ordering the vertices of the complete graph with a prescribed first vertex. Thus $`4^2<3\cdot6`$. This rules out proving the result by unrestricted edge log-submodularity. Also, projecting orientations of a wide strip onto a common narrower strip gives a sum of products of fiber sizes without control of its sign relative to the product of averages. The signed packing argument supplies the comparison through the dual faces.

The theorem makes no claim for $`x<1`$ or $`y<0`$. In particular, (2) uses $`x-1\ge0`$ and $`(x-1)y/x\ge0`$ to control the signs. No general one-source theorem for arbitrary nonplanar products is inferred.
