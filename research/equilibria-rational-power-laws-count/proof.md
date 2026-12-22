# Complex equilibrium counts for mixed rational powers

## Theorem

Fix $n\ge 1$. For each $i$ let $p_i,q_i$ be relatively prime positive integers with $p_i>q_i$, and set
```math
e_i=p_i/q_i,\qquad d_i=p_i-q_i,\qquad s_i=d_i/q_i,\qquad
E=\sum_i e_i,\quad S=\sum_i s_i,\quad Q=\prod_i q_i.
```
Take complex data satisfying
```math
\Delta=\prod_i (m_i a_i b_i)\prod_{i<j}(a_i-a_j)(b_i-b_j)\ne0.
\qquad\text{(1)}
```
In $\mathbb A^2\times(\mathbb G_m)^n$ consider the scheme $X$ cut out by
```math
r_i^{q_i}=(z-a_i)(w-b_i),\qquad
(z,w)=\sum_i m_i r_i^{-p_i}(z-a_i,w-b_i).
\qquad\text{(2)}
```
Here $z,w$ are independent isotropic coordinates. The variables $r_i$ run through all branches, and zero position coordinates are allowed.

**Then $`X`$ is finite of length**
```math
\boxed{N=Q\left[1+E^2-\sum_i s_i^2\right].}
\qquad\text{(3)}
```
Length is the dimension of the coordinate algebra over $\mathbb C$, equivalently the sum of the dimensions of the local algebras. The formula holds for every parameter in (1). For each exponent list, the points are simple on a nonempty Zariski open set of parameters. In fact, with any such data fixed, replacing $m_i$ by $\varepsilon m_i$ gives only simple points for all but finitely many $`\varepsilon\in\mathbb C^*`$, including all sufficiently small nonzero scalars.

Sections 1–5 give the intersection proof and generic simplicity. [The scaling proof](continuation.md) proves the stronger assertion about scalars and gives another derivation of (3). The product construction and translation argument extend the [supplied Newtonian case](base/proof.md). The compactification and both types of boundary multiplicity will be computed for the individual exponents.

## 1. The simultaneous root curves

Let $A$ be the normalization of $\mathbb P^1_z$ in the extension obtained by adjoining
```math
u_i^{q_i}=z-a_i,\qquad 1\le i\le n.
```
We verify the degree, the finite chart and the places at infinity. We use the standard correspondence between finite extensions of a complex function field in one variable and finite maps of smooth projective curves, via normalization. In particular the normalized local rings at closed points are discrete valuation rings.

**Finite chart and degree.** For any initial segment of the list the affine coordinate algebra with the displayed relations is free over $\mathbb C[z]$, with basis the monomials of exponents $`0\le k_i<q_i`$ by monic division. The chart is smooth. Where every $u_i$ is nonzero, all the derivatives $q_i u_i^{q_i-1}$ are units, so $z$ minus its value is a parameter. Over $a_i$ only $u_i$ vanishes. Solve for $z=a_i+u_i^{q_i}$ and then locally for the other roots, so $u_i$ is a parameter. These arguments include $q_i=1$.

Inductively the chart is integral. Start with the affine line. Before adjoining $u_i$, any point over $a_i$ has $z-a_i$ as uniformizer by the previous paragraph and distinctness of the sites. Hence $T^{q_i}-(z-a_i)$ is Eisenstein there for $q_i>1$ and is linear for $q_i=1$. The generic algebra remains a field, of degree multiplied by $q_i$. The affine algebra injects into it by freeness. This proves the induction. The full smooth chart is normal and finite over the affine line, hence is exactly its normalization in this field. Thus $A$ has degree $Q$ over the line, with $Q/q_i$ points of index $q_i$ over $a_i$ by independent choices of the other roots. We call all these fibers site fibers even in the unramified case.

**Infinity.** Write $\ell=\mathrm{lcm}_i q_i$ and $\lambda_i=\ell/q_i$. At a place over infinity let $h$ be the pole order of $z$. Then $q_i\mathrm{ord}(u_i)=-h$, so $\ell\mid h$. For the opposite bound, in the completed base field $\mathbb C((x))$, $x=1/z$, all roots are in $\mathbb C((x^{1/\ell}))$ since they have the form
```math
\zeta_i x^{-1/q_i}(1-a_i x)^{1/q_i},\qquad \zeta_i^{q_i}=1
```
with the binomial series of constant term one. The completed field at each place is generated over the completed base by the images of the $u_i$ (the resulting finite subextension is complete and contains the dense original field). Embedded in an algebraic closure of the completed base, it is therefore a subfield of this degree-$`\ell`$ extension. Its ramification index $h$ is at most $\ell$. Consequently every index is $\ell$. The fiber has $Q/\ell$ points since the sum of the indices is the degree, all residue fields being $\mathbb C$. For any uniformizer $t$ there we have
```math
z=t^{-\ell}Z,\qquad u_i=t^{-\lambda_i}U_i
\qquad\text{(4)}
```
with $Z,U_i$ units. This computation avoids using singular points of a naive projective closure.

Define $B$ in the same way with $w,b_i,v_i$ in place of $z,a_i,u_i$. Denote the reduced divisors over the sites by $A_i,B_i$ and those at infinity by $A_\infty,B_\infty$. Write $P=A\times B$ and let $P^\circ$ be the product with all those fibers removed on the respective factors. It is affine, a principal open in the product of the finite charts.

**Covering factor.** On $P^\circ$, $r_i=u_i v_i$ gives the distance relations in (2). Conversely, over the scheme defined by these relations with all $r_i$ invertible, every $z-a_i,w-b_i$ is a unit. Adjoin $u_i^{q_i}=z-a_i$ and recover $v_i=r_i/u_i$. These constructions are inverse on coordinate rings. The resulting map from $P^\circ$ is finite free of rank $Q$ by monic division and étale by the unit derivatives. The pulled-back forces are
```math
f=z-\sum_i m_i u_i^{-d_i}v_i^{-p_i},\qquad
g=w-\sum_i m_i u_i^{-p_i}v_i^{-d_i}.
\qquad\text{(5)}
```
The coordinate algebra cut out by $f,g$ on $P^\circ$ is still free of rank $Q$ over that of $X$, by base change. In particular finite dimension upstairs implies finite dimension downstairs and the lengths differ by exactly $Q$, including at special masses.

## 2. The two sections

For divisors $D,H$ on $A,B$ let $\mathcal L(D,H)$ be the tensor product of the pullbacks of $\mathcal O_A(D)$ and $\mathcal O_B(H)$. Set
```math
D_A=\ell A_\infty+\sum_i d_i A_i,\qquad H_A=\sum_i p_i A_i
```
and likewise define $D_B,H_B$. The rational functions $f,g$ give regular sections $F,G$ of $\mathcal L(D_A,H_B)$ and $\mathcal L(H_A,D_B)$ respectively. Indeed, each root vanishes simply on its site fiber and has poles only at infinity. At infinity (4) makes the inverse powers vanish, while $z$ has pole order $\ell$ and the analogous assertion holds for $w$. Thus the divisors bound the polar orders on all prime divisors, which suffices on the smooth product. Equivalently, local representatives of the sections are given by multiplying by the indicated local equations for the effective divisors. The degrees on the respective factors are
```math
\begin{aligned}
D&=\deg D_A=\deg D_B=\ell\,Q/\ell+\sum_i d_i Q/q_i=Q(1+S),\\
H&=\deg H_A=\deg H_B=\sum_i p_i Q/q_i=QE .
\end{aligned}
\qquad\text{(6)}
```
Let $Y$ be the common zero scheme of $F,G$. It restricts to the two equations (5) on $P^\circ$.

## 3. Local equations along the boundary

At a point of $P$, parameters on the two smooth curves give a completed local ring $\mathbb C[[x,y]]$. Calculations of colength can be made there. For example $(x^a,y^b)$ has quotient basis $x^i y^j$ with $`0\le i<a`$, $`0\le j<b`$. A quotient of finite length in the completion has the same length in the local ring, by faithful flatness of completion and the unchanged quotients by powers of the maximal ideal.

### Finite coordinates

There is at most one vanishing root on each factor. If just one index $i$ occurs, whether on one or on both factors, clearing the poles leaves only the $i$ summand nonzero in each residue. This follows from $p_i,d_i>0$, and that summand is a unit by (1). Hence no intersection occurs.

Suppose the vanishing roots are $x=u_i$ and $y=v_j$ with $i\ne j$. Using regular remainders $R,T$ obtained by leaving out both indices in (5), the local representatives are
```math
\begin{aligned}
F&=x^{d_i}y^{p_j}R-m_i v_i^{-p_i}y^{p_j}-m_j u_j^{-d_j}x^{d_i},\\
G&=x^{p_i}y^{d_j}T-m_i v_i^{-d_i}y^{d_j}-m_j u_j^{-p_j}x^{p_i}.
\end{aligned}
\qquad\text{(7)}
```
In the coefficient matrix on $(x^{d_i},y^{d_j})^t$, absorb the first term of $F$ into the first column and the first term of $G$ into the second. The off-diagonal entries are divisible by $y^{q_j}$ and $x^{q_i}$ respectively. The diagonal residues are those of $-m_j u_j^{-d_j},-m_i v_i^{-d_i}$, both nonzero. The matrix is invertible. The ideal is $(x^{d_i},y^{d_j})$, of length $d_i d_j$.

### Infinity

At two infinities the sections have nonzero leading residues, since $t^\ell z$ is a unit and likewise on $B$. With $z$ infinite and $w$ finite outside the site fibers, $F$ has that same unit residue. It remains to consider $A_\infty\times B_j$. Put $y=v_j$, use $t$ from (4), and define $k_i=\lambda_i p_i=\ell e_i$. In the first row the factor $t^\ell$ clearing $z$ combines with $t^{\lambda_i d_i}$ to give $t^{k_i}$. In the second row the factor from $u_i^{-p_i}$ is already $t^{k_i}$. Thus the local equations, obtained by multiplying by $t^\ell y^{p_j}$ and $y^{d_j}$ respectively, are
```math
\begin{aligned}
F&=y^{p_j}C-m_j U_j^{-d_j}t^{k_j},&
C&=Z-\sum_{i\ne j}m_i t^{k_i} U_i^{-d_i}v_i^{-p_i},\\
G&=y^{d_j}D'-m_j U_j^{-p_j}t^{k_j},&
D'&=w-\sum_{i\ne j}m_i t^{k_i} U_i^{-p_i}v_i^{-d_i}.
\end{aligned}
\qquad\text{(8)}
```
All coefficients are regular. On $(t^{k_j},y^{d_j})^t$ the matrix is
```math
\begin{pmatrix}
-m_j U_j^{-d_j} & y^{q_j} C\\
-m_j U_j^{-p_j} & D'
\end{pmatrix}.
```
Its determinant has residue $-m_j U_j(0)^{-d_j} b_j\ne0$. Hence the ideal is $(t^{k_j},y^{d_j})$ of length $k_j d_j$. Interchanging the two factors and equations gives the same length at $A_j\times B_\infty$ using $a_j\ne0$, and excludes every remaining point at infinity.

### Finiteness

All boundary intersections are isolated. Any positive-dimensional irreducible component of $Y$, with its reduced structure, would be projective and contained entirely in the affine open $P^\circ$. Every regular function on an irreducible projective variety is constant, since its image in $\mathbb P^1$ is closed and misses infinity. Applied to affine coordinates this would make the component a point. Thus $Y$ is zero-dimensional and finite. The covering factor in §1 gives finiteness of $X$.

## 4. Counting the intersection

The sections form a regular sequence at their common zeros, since they generate a parameter ideal in a regular local ring of dimension two, hence in a Cohen–Macaulay ring. Elsewhere at least one is a unit in a local frame. The Koszul resolution of $\mathcal O_Y$ therefore has terms
```math
0\to\mathcal L(-D_A-H_A,-H_B-D_B)
\to\mathcal L(-D_A,-H_B)\oplus\mathcal L(-H_A,-D_B)
\to\mathcal O_P\to\mathcal O_Y\to0.
```
For effective divisors $I,J$ of degrees $i,j$ on the respective curves,
```math
\chi(\mathcal L(-I,-J))=\chi(\mathcal O_P)-j\chi(\mathcal O_A)-i(\chi(\mathcal O_B)-j).
```
Indeed subtracting a point from a line bundle on a curve decreases Euler characteristic by one by the restriction exact sequence. Starting on the product, subtract the $j$ horizontal fibers one at a time. Each restriction is trivial on $A$ since a pullback from $B$ restricts to a constant line. Then subtract the $i$ vertical fibers, each restriction giving $\mathcal O_B(-J)$ up to a constant line. This works with repeated points as well. Taking Euler characteristics in the resolution cancels the constant and linear terms. Since a finite scheme has Euler characteristic equal to length, we obtain
```math
\mathrm{length}\, Y=(D+H)(H+D)-DH-HD=D^2+H^2 .
```

For each ordered $i\ne j$ there are $(Q/q_i)(Q/q_j)$ finite crossings of type (7). For each $j$ there are $(Q/\ell)(Q/q_j)$ crossings of type (8) in each orientation. Their respective total lengths are
```math
Q^2\sum_{i\ne j}s_i s_j,\qquad 2Q^2\sum_j e_j s_j .
```
Subtracting them and applying the rank-$`Q`$ cover now gives
```math
\begin{aligned}
Q\mathrm{length}\, X
&=Q^2\left((1+S)^2+E^2-\sum_{i\ne j}s_i s_j-2\sum_i e_i s_i\right)\\
&=Q^2\left(1+E^2-\sum_i s_i^2\right),
\end{aligned}
```
since $\sum_{i\ne j}s_i s_j=S^2-\sum_i s_i^2$ and $e_i s_i=s_i+s_i^2$. This proves (3). Equivalently,
```math
N=Q+\sum_i (2p_i-q_i)\frac Q{q_i}
+\sum_{i\ne j}p_i p_j\frac Q{q_i q_j}.
\qquad\text{(9)}
```
The last expression exhibits integrality, positivity and the convention for $n=1$, when $N=2p_1$. At $e_i=3/2$ throughout it gives $2^{n-2}(9n^2-n+4)$.

## 5. Generic simplicity by translation

Let $U$ be the parameter open set (1), of dimension $3n$. In the full solution scheme over $U$ introduce
```math
\alpha_i=a_i-a_1,\quad \beta_i=b_i-b_1,\quad
Z_0=z-a_1,\quad W_0=w-b_1,
\qquad \alpha_1=\beta_1=0 .
```
Start with the $3n$ variables $(\alpha_i,\beta_i)_{i>1},(m_i)_i,Z_0,W_0$ on the open where every $(Z_0-\alpha_i)(W_0-\beta_i)$ is nonzero. Adjoining its $q_i$-th root $r_i$ for each $i$ is finite étale by the unit derivatives. On this smooth scheme the forces prescribe
```math
a_1=\sum_i m_i r_i^{-p_i}(Z_0-\alpha_i)-Z_0,\qquad
b_1=\sum_i m_i r_i^{-p_i}(W_0-\beta_i)-W_0.
```
Recover the remaining coordinates by addition and restrict to (1). This construction and the original subtractions are mutually inverse on schemes, so the total solution scheme is smooth of pure dimension $3n$.

Each irreducible component dominates $U$ by the fiber dimension theorem, since all fibers are finite and the dimensions agree. The extensions of function fields are finite separable in characteristic zero. Thus relative differentials vanish at each generic point, and the differential to $U$ there has full rank. The closed rank-drop locus has dimension less than $3n$, as does the closure of its image. Away from this closure each fiber has zero Zariski tangent space at every point, since that space is the kernel of the differential. Its local maximal ideals vanish by Nakayama's lemma. This proves generic simplicity.

For the stronger conclusion at fixed sites and fixed mass ratios see [the scaling argument](continuation.md). The [verification notes](lean/README.md) specify the parts of the proof checked in Lean.
