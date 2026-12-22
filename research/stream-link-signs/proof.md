# When a link between stream patches changes the sign predicted by local growth

We use [Nguyen, Tang, Veprauskas, Wu and Zhou, arXiv:2503.13747v1](https://arxiv.org/pdf/2503.13747), equations (2.1)–(2.3), assumptions A1–A3, Definitions 5.1–5.2 and §6. All graphs are finite. Write $a=d+q>d>0$. The underlying undirected graph is connected, its occupied levels are $0,\ldots,H$, and every edge joins consecutive levels. Both directions occur, at rate $a$ going down (level increasing) and $d$ going up. The off-diagonal entry $L_{ij}$ is the rate from $j$ to $i$, and each column sums to zero. Added links are within a level. Number our examples from zero, retaining the paper's one-based labels when discussing its table.

Normalize by the common carrying capacity $K>0$. Thus $x=u/K$, actual biomass is $K M$ with $M=\sum x_i$, and all signs are unchanged. For $Q=L+kE$ put
```math
F(x,k)=Qx+r\circ x\circ(1-x),\qquad
\rho(k)=s(Q+\mathrm{diag}\,r),\qquad k\ge0.
```
Here $s$ is the maximum real part among eigenvalues and $r\ge0$ is nonzero. Write $b=e_j-e_i$. For $i\to j$, $E=b e_i^T$. For $i\leftrightarrow j$, $E=b(e_i-e_j)^T$. In both cases $Ex=b t$, with $t=x_i$ or $x_i-x_j$, respectively.

## 1. Equilibrium and response

We include details for rates that may vanish. By Perron–Frobenius applied after a positive diagonal shift, an irreducible Metzler matrix has positive left and right eigenvectors at its simple spectral bound. In particular $Q$ has a positive null vector $p$ by conservation. A small multiple of $p$ has $F\ge0$ and a sufficiently large one has $F\le0$. In the order interval between them, $x\mapsto x+\epsilon F(x,k)$ is order preserving for sufficiently small $\epsilon>0$ (all partial derivatives are nonnegative there), and maps the interval into itself. Iteration from below converges coordinatewise to a positive equilibrium. For two such equilibria $x,y$, if $c=\max_i x_i/y_i>1$, then
```math
F(cy,k)=-c(c-1)r\circ y^2\le0 .
```
At a contact coordinate $x_i=cy_i$ the difference $F_i(cy,k)-F_i(x,k)$ is a sum of nonnegative incoming terms. It must vanish, forcing $r_i=0$ and contact at all predecessors. Irreducibility contradicts $r\ne0$. Reversing the roles proves uniqueness.

At equilibrium put
```math
J=Q-\mathrm{diag}(h),\quad h_i=r_i(2x_i-1),\qquad v=-J^{-T}\mathbf1 .
```
Since $Jx=-r\circ x^2\le0$ with a strict entry, multiplication by a positive left Perron vector gives $`s(J)<0`$. Thus $`-J^{-1}=\int_0^\infty e^{sJ}\,ds`$ is entrywise positive (shift and use the exponential series). In particular $v>0$. The implicit function theorem and uniqueness give a smooth branch at each finite $k$, with right derivatives at zero. Differentiation gives
```math
x'=-J^{-1}Ex,\qquad M'=v^TEx=t(v_j-v_i).\qquad\text{(1)}
```

**Shape of a single-link response.** If $t=0$ anywhere for a symmetric link, that equilibrium solves every member of the family and is constant by uniqueness. Otherwise $t$ never vanishes. A second differentiation gives
```math
Jx''+2Ex'-2r\circ(x')^2=0,\qquad
\left(\frac{M'}{t^2}\right)'=
-\frac{2}{t^2}\sum_l v_l r_l(x_l')^2\le0 .\qquad\text{(2)}
```
Indeed $v^TEx'=t'(v_j-v_i)$. For positive rates the inequality is strict since $Jx'=-bt\ne0$. Consequently a negative initial derivative stays negative. For positive rates any interior stationary point of a nonconstant response is a strict maximum and there is at most one.

## 2. Exact biomass reversal

Use the levels $`\{0,1\},\{2,3\}`$ with pairs $02,03,13$, $d=3,q=1,K=1$. The path $2,0,3,1$ connects the graph. Its movement matrix is
```math
L=\begin{pmatrix}
-8&0&3&3\\0&-4&0&3\\4&0&-3&0\\4&4&0&-6
\end{pmatrix}.
```
Take
```math
x=\tfrac1{1000}(868,965,1091,1185)^T,\qquad
r=\left(\tfrac{7250}{7161},\tfrac{12200}{1351},
\tfrac{199000}{99281},\tfrac{80}{79}\right)^T.
```
These entries satisfy $r_i=- (Lx)_i/[x_i(1-x_i)]$, so $x$ is the equilibrium at zero. All rates are positive, $r_2>r_3$, and $`1<x_2<x_3`$. Direct multiplication gives $J^T v=-\mathbf1$ for
```math
v=\left(
\tfrac{618759959260079}{1140030135013242},
\tfrac{2350353854346953}{10450276237621385},
\tfrac{1674161049374177}{3420090405039726},
\tfrac{3737987248450773}{8360220990097108}
\right)^T .
```
By (1),
```math
M'_{2\to3}(0)=-\frac{3479916714540856267}{75241988910873972000},
\qquad
M'_{2\leftrightarrow3}(0)=\frac{149913918958222039}{37620994455436986000}.
```
This reverses both predictions on an interval by continuity. Equation (2) makes the directed decrease strict for **all** finite $k\ge0$. The reverse direction $3\to2$ has positive initial derivative by (1), reversing the slower-to-faster prediction too.

**Independent interval proof.** For each mode the following rows give $z^-,z^+$ for lower and upper bounds $x+kz^\pm/10^5$ on the modified equilibrium, for $0\le k\le1/1000$.

| Mode | Lower | Upper |
|---|---|---|
| directed | $(-2192,3740,-21975,15597)$ | $(-2106,3837,-21866,15715)$ |
| symmetric | $(142,-375,1834,-1408)$ | $(229,-278,1943,-1290)$ |

For $w=z^\pm/10^5$ the residual divided by $k$ extends to the affine function $Jw+Ex+k(Ew-r\circ w^2)$. At both interval endpoints its entries are nonnegative for the lower bound and nonpositive for the upper bound. The two lines are ordered and stay in $(0,2]^4$. These rational checks are included in the verifier. Apply the order interval argument of §1, with step $1/100$ valid since the outflow is at most 8 and each $`r_i<10`$. The directed upper slope sums to a negative number, the symmetric lower slope to a positive number. This proves strict biomass comparisons with the baseline throughout the stated punctured interval independently of computing derivatives.

## 3. Why the tabulated biomass cases work

Call two same-level vertices **twins** if their unmodified neighbor sets coincide. Their rates to and from each external vertex are then identical. A pair of leaves with the same parent is the simplest example.

**Level bounds.** With symmetric additions (including $k=0$), put $P_l=(a/d)^{f(l)}$, where $f$ is the level. Detailed balance $Q_{lm}P_m=Q_{ml}P_l$ holds. Thus $(Qx)_l$ is a sum of $Q_{lm}P_m(x_m/P_m-x_l/P_l)$ over $m\ne l$. At a minimum of $x/P$ it is nonnegative. If the minimum is less than $(d/a)^H$, the minimizing coordinate is below one, so the equilibrium equation forces zero growth rate there and equality at every neighbor. Propagating gives a contradiction. The maximum argument is identical with reversed inequalities above 1. Hence
```math
(d/a)^{H-f(l)}\le x_l\le (a/d)^{f(l)}.\qquad\text{(3)}
```
If the lower extreme of $x/P$ is attained at $(d/a)^H$, the same propagation forces $x=P(d/a)^H$ and growth rates supported only at level $H$. Conversely that profile then solves the equation. Equality at the upper extreme works the same way with growth supported only at level zero. In particular, with all rates positive and $H\ge1$, all bottom patches are strict sinks and all top patches strict sources.

**Twin comparison.** Write $x_i=X,x_j=Y$ and let $D$ be either twin's external outflow, $I$ its incoming external flux, and $B=1+\sum_{l\ne i,j}L_{li}v_l$. Each is common to the two equations, with $D,I,B>0$. For a symmetric link set $C=I+k(X+Y)$ and $A=D+2k$. The two equilibrium equations read
```math
C=A z+r_l z(z-1),\qquad (l,z)=(i,X),(j,Y).
```
The quadratic minus $C$ has exactly one positive root (also for the linear case), with negative sign below it and positive sign above it. Thus both roots are above one, equal to one, or below one according as $C-A$ is positive, zero, or negative. Crossing one would make $X=Y=1$ and hence the equilibrium independent of $k$. On the sink side the larger rate gives the smaller root, on the source side the larger root, by testing the other quadratic at the first root.

The two adjoint equations are
```math
(A+h_l)v_l=B+k(v_i+v_j).
```
The right side is common and strictly positive. Thus $v_j-v_i$ has the sign of $h_i-h_j$. To compare these even though both $r_l$ and $z$ vary, on the sink side use
```math
h_l=(C-Az)\left(\frac1z+\frac1{z-1}\right).
```
The product strictly decreases between distinct roots since the first factor is nonnegative and strictly decreasing there and the second is positive and decreasing. On the source side with $z>1/2$, use
```math
h_l=(Az-C)\left(\frac1{1-z}-\frac1z\right),
```
which strictly increases by the same reasoning with increasing factors. At $k=0$ the formulas compare the adjoints also for either directed perturbation. This is the precise use of twin structure. In the counterexample **both** the equilibrium input and the adjoint right side can differ, as can the outflows.

Consequently for twin sinks the symmetric derivative is negative at every finite $k$ if the rates differ, zero if they agree. A directed link initially has the sign of $r_i-r_j$. For twin sources the symmetric derivative is positive with unequal rates whenever the roots stay above $1/2$ and below one, and the same initial directed sign holds. In B.1, B.2, B.5 and B.7 apply (3) at level two. In B.3, B.4, B.6 and B.8 use (3) at level zero with $(d/a)^2>1/2$, precisely the table's strict threshold. Thus **all eight** rows hold with the indicated strict signs for positive rates and unequal linked rates. Under A1, for bottom pairs with growth supported only at the bottom, or top pairs with growth supported only at the top, the symmetric derivative is zero and the directed initial sign still follows from $h_l=r_l$ at $z=1$. Equal linked rates give constant symmetric biomass and zero directed initial derivative. These qualifications matter for an unconditional reading of the table.

**Stronger directed conclusion for bottom twins.** Suppose all rates are positive and $r_i>r_j$. There is exactly one maximum at positive finite $k$ for $i\to j$. To prove this, the directed adjoint equations give
```math
(D+k+h_i)v_i=B+kv_j,\qquad (D+h_j)v_j=B .
```
Hence $v_j-v_i$ has the sign of $h_i-h_j$ since $D+k+h_i>0$. Initially $`X<Y`$ and $Y>1$. They stay so. At a first equality $X=Y\ge1$ subtraction would require $(r_i-r_j)X(X-1)+2kX=0$, impossible at $k>0$. At a first $Y=1$ with $`X<1`$, replace the pair by their average for the minimum argument of (3). In detail, take the minimum of $x_l/P_l$ outside the pair together with $(X+Y)/(2P_i)$, strictly below $(d/a)^H$. At an outside minimizer the incoming terms from the twins combine exactly as if each had their average, so positive growth and nonnegative movement are incompatible. At a minimizing pair the sum of their movement terms is nonnegative (the added flux cancels and both outflows are $D$), and $r_iX(1-X)>0$. This too is impossible.

All coordinates are bounded uniformly in $k$ because summing the equilibrium equations gives $\sum r_l(x_l-1/2)^2=\sum r_l/4$. The donor equation $kX=I-DX+r_i X(1-X)$ now gives $X\to0$, while $Y>1$. Thus $`h_i-h_j<0`$ eventually. The strict decrease in (2) and the initial sign give the assertion. For the opposite ordering (2) gives decrease throughout, including for equal positive rates once $k>0$.

**The same for top twins.** Suppose all rates are positive, $r_i>r_j$ and $(d/a)^H>1/2$. There is again exactly one maximum at positive finite $k$ for $i\to j$. The initial sign is positive by the comparison above. As $k\to\infty$ the donor equation gives $X\to0$, so $`\limsup(h_i-h_j)\le -r_i+r_j<0`$, because $h_j=r_j(2Y-1)>-r_j$. Here $D+k+h_i=I/X+r_iX>0$ by the donor equation, so $v_j-v_i$ has the sign of $h_i-h_j$. The response is therefore eventually decreasing, and (2) gives exactly one maximum. This argument uses only $Y>0$. A second AI referee supplied it.

## 4. A sharp neighborhood criterion

Fix any such stream with $H\ge1$, fixed $d,q>0$, and two vertices $i,j$ on the bottom level. The following are equivalent.

1. Their neighbor sets coincide.
2. For every strictly positive growth vector, the symmetric link has $M'(0)\le0$.
3. For every strictly positive growth vector with unequal endpoint rates, the link from the faster to the slower has $M'(0)\ge0$.

In item 2 one may equivalently require nonincrease for all $k$. On the **top** level, if $(d/a)^H>1/2$, the same equivalence holds with item 2's inequality reversed (and nondecrease). In fact the failure constructions below for unequal neighborhoods on top need no drift restriction.

Sufficiency is §3. For necessity let $m_l$ denote the number of neighbors of an endpoint. Let $c$ be the incoming rate per neighbor, $b_0$ the outgoing rate and $g=c-b_0$. At bottom these are $a,d,q$, at top $d,a,-q$. We will vary positive growth rates at fixed movement.

First send all growth rates to infinity as $r_l=R_l/\epsilon$ with $R_l>0$ fixed. For both endpoints,
```math
x_l=1+\epsilon F_l/R_l+o(\epsilon),\qquad
v_l=\epsilon G_l/R_l+o(\epsilon),\qquad
F_l=m_l g,\quad G_l=1.\qquad\text{(4)}
```
We will also use the variant where one vertex $p$ adjacent to $i$ but not $j$ (relabel if needed) retains a finite rate $s>0$. Write $C_p=\sum_{l\ne p}L_{pl}$, $D_p=-L_{pp}$. Let $y$ be the unique positive root of $C_p-D_p y+s y(1-y)=0$, and put
```math
V=1/[D_p+s(2y-1)]>0.
```
Now (4) holds with
```math
F_i=m_i g+c(y-1),\quad F_j=m_jg,\qquad G_i=1+b_0 V,\quad G_j=1.\qquad\text{(5)}
```

To justify both expansions, multiply equilibrium equations at the large-rate sites by $\epsilon$. At zero the solution of interest has ones there, and $y$ at the exceptional site if present. The derivative matrix in these variables is triangular with diagonal $-R_l$ and, if present, $-1/V$ (the negative slope at the positive root, since $D_p+s(2y-1)=C_p/y+sy$). Apply the implicit function theorem and positivity and uniqueness. Differentiation at zero gives $(Lx(0))_l/R_l$ at large-rate sites, as claimed. Likewise multiply the adjoint equations at those sites by $\epsilon$. At zero they force $v_l=0$ there and $v_p=V$ if present, with invertible triangular coefficient matrix. Differentiating gives $(1+L_{pl}V)/R_l$ when $p$ is present and $1/R_l$ otherwise. No limit of singular inverses is assumed.

For item 3, take (5) and $`1<R_i/R_j<1+b_0 V`$. Then $r_i>r_j$ yet $v_i>v_j$ for sufficiently small $\epsilon>0$, the wrong sign in (1).

For item 2 we seek $F_i/F_j\ne G_i/G_j$, with both ratios positive and both $F$'s of sign $g$. If $m_i\ne m_j$, (4) already does it. If $m_i=m_j=m$, take (5) with $s$ sufficiently large. We have $y\to1$ by the positive quadratic root formula. Equality of the ratios would require
```math
c(y-1)[D_p+s(2y-1)]=m g b_0 .
```
The left side is $c[C_p-D_p+s(y-1)^2]$ by the root equation. Since $y-1=(C_p-D_p)/(D_p+sy)$, this tends to $c(C_p-D_p)$. If the limit is the required value, it is nonzero and $y\ne1$ for every finite $s$, so the extra square precludes equality even then. Thus an appropriate finite $s$ exists. Choose $R_i/R_j$ strictly between the ratios. Then $(F_i/R_i-F_j/R_j)(G_j/R_j-G_i/R_i)$ has sign $g$, by factoring out $F_j G_j/R_i^2$. Equation (1) now gives the wrong sign for sufficiently small $\epsilon>0$. All endpoints have the required sink or source status by (3). This proves necessity for each property separately.

## 5. Exact reversal of invasion growth

Return to the four-patch $L$ of §2, this time with **different** rates $r=(5,4,1,1)$. Add $0\to1$. The string is a single edge, as in G.3–G.6. The upstream level has no other patches, and **all** adjacent patches on the receiving level have equal intrinsic rate. Even if both directions of the original streams count as feeding the level, that set is still $`\{2,3\}`$.

Write $A(k)=L+\mathrm{diag}\,r+kE$. Expansion in the first column gives
```math
\begin{aligned}
p_k(z)&=\det\begin{pmatrix}
z+3+k&0&-3&-3\\-k&z&0&-3\\-4&0&z+2&0\\-4&-4&0&z+5
\end{pmatrix}\\
&= z^4+10z^3-5z^2-114z+72+k(z^3+7z^2-14z-48).
\end{aligned}
```
For both $k=0,1$ the first three intervals are $(-10,-9),(-5,-4),(0,1)$. The last intervals are respectively
```math
(116/41,1061/375),\qquad(278/97,321/112).
```
On the four successive pairs of endpoints the signs are $(+,-),(-,+),(+,-),(-,+)$ in both cases. Thus four distinct real roots exhaust each quartic. The checker additionally counts by Sturm variations. The last intervals are disjoint in increasing order, hence $\rho(1)>\rho(0)$.

In fact $\rho'(k)>0$ at **every** finite $k\ge0$. At the largest old root $z_0$ the coefficient $p_1-p_0$ is negative, by bounding positive powers at the upper endpoint and the negative linear term at the lower. Also $p'_0(z_0)>0$ by the other three roots. Implicit differentiation gives strict increase initially. For clarity, the following rank-one argument is the known monotonicity mechanism of [Hadeler and Thieme (2008)](https://doi.org/10.1007/s00285-008-0185-z), cited in §3.2 of Nguyen et al. The spectral bound is always a simple real eigenvalue by irreducibility, so varies smoothly. For any single directed edge the characteristic polynomial is affine in $k$ by column linearity. If the derivative of the bound vanishes, both coefficients vanish at that root, which is then a fixed eigenvalue for every $k$. The set where it equals the bound is closed by continuity and relatively open by simplicity. Thus the bound would be constant, impossible here. This argument also shows that in general the initial strict sign for one edge persists.

## 6. A test for every ordered string on a set, and the six growth rows

Fix a set $S$ of at least two vertices at a common level. Hold the movement matrix and all intrinsic rates on its complement $T$ fixed. Allow the rates on $S$ to vary freely subject to A1. A string is a directed simple path on any subset of $S$ with at least one edge, each added at the same rate $k$. The result below also works for fixed positive multiples of $k$ on the edges.

Let $W=\mathrm{diag}((d/a)^{f(l)/2})$. The matrix $W L W^{-1}$ is symmetric by detailed balance. In $S,T$ order write
```math
W A(k) W^{-1}=
\begin{pmatrix}
D+\mathrm{diag}\,r_S+k E_S & U\\
U^T & B
\end{pmatrix},\qquad
C(z)=D+U(zI-B)^{-1}U^T .
```
Here $A(k)$ denotes the growth matrix for the current problem. $D$ is the diagonal of unmodified movement on $S$, $E_S$ is unchanged by the similarity, and $B$ includes the rates on $T$. For $z>s(B)$ the inverse is entrywise nonnegative by the shifted exponential integral, strictly positive within each connected component of $T$. Every such component touches $S$. At the Perron root $z=\rho(k)$ we indeed have $z>s(B)$, by strict Perron comparison with a proper principal submatrix after a large shift. Eliminating $T$ from the left and right eigenvector equations gives the reduced matrix $C(z)+\mathrm{diag}\,r_S+kE_S$ at eigenvalue $z$. The graph of the off-diagonal entries of $C(z)$ on $S$ is connected, since paths between consecutive visits to $S$ have their interiors in single components of $T$.

**Criterion.** The following are equivalent.

* For every choice of rates on $S$, each single edge from a faster to a slower patch in $S$ has $\rho'(0)\le0$.
* As a rational matrix function, $C(z)=\alpha(z)I+\beta(z)\mathbf1\mathbf1^T$.
* For every choice of rates on $S$, every string with strictly decreasing intrinsic rates along it has $`\rho'(k)<0`$ for every finite $k\ge0$.

The test is equality of all diagonal entries and equality of all off-diagonal entries after clearing $\det(zI-B)$. For pairs the symmetry of the reduction is related to the familiar [cospectrality criterion of Kempton, Sinkovic, Smith and Webb](https://arxiv.org/abs/1906.07705). We prove the growth implications directly.

Let $x,y$ now denote positive right and left eigenvectors of the full transformed matrix. Differentiating the eigenvalue equation and multiplying by $y^T$ yields
```math
\rho'=\frac{\sum_{l\to m} c_l x_l (y_m-y_l)}{y^Tx},\qquad\text{(6)}
```
where the actual edge rate is $kc_l$, with $c_l>0$.

For necessity take any sufficiently large real $z$ and prescribe a vector $w\in(1,2)^S$. Set
```math
r_l=z-\frac{(C(z)w)_l}{w_l}\quad(l\in S).
```
These rates are positive uniformly for such $w$ since $C(z)\to D$. The vector with components $w$ and $(zI-B)^{-1}U^Tw$ is positive and is both a left and a right Perron vector at zero by symmetry and the block equations. If $w_i=w_j$ but $r_i>r_j$, increase $w_j$ slightly, recalculating the rates. Their ordering persists by continuity while (6) is strictly positive for $i\to j$, a contradiction. Likewise $r_j>r_i$ is impossible. Thus rows $i,j$ of $C(z)$ agree as linear functionals on the relatively open portion of $w_i=w_j$, hence on that whole hyperplane. They agree in every column outside $i,j$, and symmetry gives equal diagonal entries. Applying this to each pair gives the claimed form for every sufficiently large $z$, hence as rational functions.

For sufficiency take $z=\rho(k)$. Connectedness gives $\beta(z)>0$. On the string, relabeled $1,\ldots,m$, set $P=\beta(z)\sum_{l\in S}y_l>0$ and $D_l=z-\alpha(z)-r_l$. Then $`D_1<\cdots<D_m`$ and the reduced **left** equations give
```math
D_m y_m=P,\qquad
(D_l+kc_l)y_l=P+kc_l y_{l+1}\quad(l<m).
```
All displayed coefficients of $y_l$ on the left are positive by the right sides. Working backwards, $D_{l+1}y_{l+1}\le P$ implies $`D_l y_{l+1}<P`$, hence $y_l>y_{l+1}$ and $D_l y_l\le P$. Formula (6) is strictly negative. The last assertion implies the first by taking one edge at zero. This proves the criterion. Its necessity concerns the family including all subpaths, not a single prescribed path in isolation.

**Applications to Table 1.** The table certificate uses one-based labels. Each pair of digits in an edge list denotes an upstream and a downstream endpoint. Each permutation word lists the images of the vertices in order. Preserving the graph, levels and exterior rates preserves the reduction, since the exterior permutation commutes with $B$ and the two permutations together preserve $U$. In G.1 and G.2 choose the three leaves for $S$, and in G.5 and G.6 the two linked leaves. The common parent gives equal rows of $U$ and scalar $D$. For example in the G.1 star $D=-aI$, $B=(r_4-3d)$ and $\beta=ad/(z+3d-r_4)$. Equivalently, for the right eigenvector the hub equation is $(z+3d-r_4)x_4=\sqrt{ad}\sum_{l\in S}x_l$. The backwards comparison proves the sign without differentiating its scalar reduction. For G.3 and G.4 choose the linked pair. In [Figure 5](https://arxiv.org/pdf/2503.13747#page=16) swapping the two arms exchanges that pair, the two intermediates have equal rates by hypothesis, and the remaining hub is fixed. Thus $C(z)$ is invariant under the swap, as required for two vertices. This proves strict decrease for **all six** illustrated growth configurations. In §5's example $D=\mathrm{diag}(-8,-4)$ for $`S=\{0,1\}`$, so even the limit of the reduction at infinity lacks this symmetry. Equal growth downstream alone cannot repair the difference.

## 7. Global increase for the symmetric counterexample

We finally strengthen the other derivative in §2 to $M'_{2\leftrightarrow3}(k)>0$ at every finite $k\ge0$. For this link $`x_2-x_3<0`$ throughout by §1 and the initial ordering. By (2) it suffices to prove $v_2>v_3$ along **some** sequence of rates tending to infinity.

By (3) the equilibria stay in a compact positive box. On a convergent subsequence as $k\to\infty$, the bottom components have the same limit $S$, since $k(x_2-x_3)$ stays bounded by the third equilibrium equation. Write the other limits as $X,Y$. Take the top equations and the sum of the bottom equations. The limiting triple is a positive zero of
```math
\begin{pmatrix}
6S-8X+r_0X(1-X)\\
3S-4Y+r_1Y(1-Y)\\
8X+4Y-9S+(r_2+r_3)S(1-S)
\end{pmatrix}.
```
It lies between the following strict lower and upper solutions, with all three residuals respectively positive and negative by substitution.
```math
l=(869,953,1140)/1000,\qquad u=(877,957,1150)/1000.
```
Indeed each row has positive logistic coefficient and nonnegative off-diagonal terms. If the zero exceeds the upper solution in some coordinate, scale the upper solution by the maximum ratio greater than one. All residuals become strictly negative, impossible at contact from above. For the lower solution scale the zero up to touch the lower solution from above if any lower bound fails, obtaining the same contradiction.

At finite $k$ set $H_l=-L_{ll}+r_l(2x_l-1)$, positive by (3). The top adjoint equations give $H_0v_0=1+4v_2+4v_3$ and $H_1v_1=1+4v_3$. Substitute these in the bottom equations. With $c=12/H_0+k$ the result is
```math
P=A v_2+c(v_2-v_3),\qquad Q=B v_3-c(v_2-v_3),
```
where
```math
P=1+3/H_0,\quad Q=P+3/H_1,\quad
A=H_2-24/H_0,\quad B=H_3-24/H_0-12/H_1.
```
In the limit let $a_l,b_l$ bound $H_l$ from below and above by substituting the two box corners (repeat the last coordinate). The following strict rational inequalities are part of the certificate verification.
```math
B_- =a_3-24/a_0-12/a_1>0,\quad A_+=b_2-24/b_0>0,
\qquad (1+3/b_0)B_->(1+3/a_0+3/a_1)A_+.
```
Thus $B>0$ and $PB>QA$ in the limit and eventually along the subsequence. If $v_2\le v_3$, then $`0<P\le A v_2`$ and $Q\ge Bv_3$, contradicting $PB>QA$. This gives the required sign and proves global increase. No convergence of the adjoints themselves is needed.
