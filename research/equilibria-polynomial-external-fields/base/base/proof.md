# The signed complex degree of planar Newtonian equilibria with a central force

## Statement

Let $n\ge1$. Work over $\mathbb C$. Write $c_i=(p_i,q_i)$ and set
```math
z=x+\mathrm i y,\qquad w=x-\mathrm i y,\qquad
a_i=p_i+\mathrm i q_i,\qquad b_i=p_i-\mathrm i q_i .
```
Both changes of coordinates are invertible. Let $E$ be the scheme of solutions of
```math
r_i^2=(z-a_i)(w-b_i),\qquad
z=\sum_i m_i\frac{z-a_i}{r_i^3},\qquad
w=\sum_i m_i\frac{w-b_i}{r_i^3}
\qquad\text{(1)}
```
in $\mathbb A^2\times(\mathbb G_m)^n$. This is the specified bilinear distance system after the same invertible linear combination of the two force equations. For a finite solution scheme one may equivalently clear the denominators and saturate by $\prod_i r_i$, as explained in §4. A point consists of the position **and** all the signed distances. Its multiplicity is the dimension of its local algebra over $\mathbb C$ when isolated.

**Theorem.** Suppose
```math
\Delta=\prod_i(m_i a_i b_i)\prod_{i<j}(a_i-a_j)(b_i-b_j)\ne0.
\qquad\text{(2)}
```
Then $E$ is finite and
```math
\boxed{\displaystyle \mathrm{length}(E)=
2^{n-2}(9n^2-n+4).}
\qquad\text{(3)}
```
For $n=1$ the factor $2^{-1}$ means $1/2$. The first counts are $6,38,164,576$. Generically all the points are simple.

For real centers, (2) with positive masses requires just that the centers be distinct and avoid the origin. For example $c_i=(i,1)$ for integer indices $1\le i\le n$, $m_i=1$, works for the length. The full range of such real parameters is a nonempty Euclidean open set in $\mathbb R^{3n}$, hence a Zariski dense subset in complex parameter space. Indeed a polynomial vanishing on an open real box vanishes identically by applying the univariate statement in each variable. Thus generic complex conditions here also have nonempty physical range.

The proof deduces finiteness directly with the given coefficients. [A second proof](continuation.md) gives explicit starting equations by scaling the masses.

## 1. Two curves and the covering factor

Use the projective curve $A\subset\mathbb P^n$ with coordinates $[T:U_1:\cdots:U_n]$ on which
```math
Z=U_i^2+a_iT^2
```
is independent of $i$. There are $n-1$ equations, none when $n=1$. On $T\ne0$ write $u_i=U_i/T$ and $z=Z/T^2$. This chart has coordinate ring
```math
\mathbb C[z,u_1,\ldots,u_n]/(u_i^2-z+a_i:1\le i\le n).
```
It is free of rank $2^n$ over $\mathbb C[z]$ by the successive monic quadratics. Where all $u_i$ are nonzero, $z$ is a local coordinate (up to subtracting its value), by solving the equations for the $u_i$. At $z=a_j$ only $u_j$ vanishes. Solve for $z=a_j+u_j^2$ and all the other $u_i$ locally, since $2u_i\ne0$ there. Thus $u_j$ is a local parameter, and there are $D=2^{n-1}$ points over $a_j$.

At $T=0$ every $U_i$ is nonzero. On the chart $U_j=1$ the remaining coordinates satisfy
```math
U_k^2=1+(a_j-a_k)T^2\quad(k\ne j).
```
Consequently there are $D$ points at infinity, each smooth with parameter $T$ in this chart. Each $u_i$ has a simple pole and $z$ has a double pole. These charts prove smoothness everywhere and show the hyperplane divisor $H_A=(T=0)$ is reduced of degree $D$. In particular this supplies a smooth completion of the simultaneous square-root cover. One can also see irreducibility directly. In $\mathbb C(z)$ the square classes of $z-a_i$ are independent by their valuations at the distinct $a_i$. In a quadratic extension by $\sqrt d$, a base element that becomes a square was either a square or $d$ times a square, by expanding $(h+k\sqrt d)^2$ and using $2hk=0$. Thus, inductively, the only original classes that become squares after the first $k$ adjunctions lie in the span of those $k$ classes. The next adjunction therefore doubles the degree, and applying the quadratic observation to this new step proves the induction claim for $k+1$. The affine ring injects into this generic field by freeness, and no component lies at infinity.

Define $B$ using $[S:V_1:\cdots:V_n]$, $W=V_i^2+b_i S^2$, $v_i=V_i/S$, $w=W/S^2$. All assertions hold with $b_i$ in place of $a_i$ and $H_B=(S=0)$. Set $P=A\times B$ and let $P^\circ$ be the affine open where $TS\prod_i U_i V_i\ne0$.

On $P^\circ$ set $r_i=u_iv_i$. On the distance scheme of (1), every $z-a_i$ and $w-b_i$ is a unit since their product is a unit. Adjoining the $u_i$ with $u_i^2=z-a_i$ then recovers $P^\circ$ exactly, by $v_i=r_i/u_i$. This is a finite free étale map of degree $2^n$ to the distance scheme, by the monic quadratics with unit derivatives. Each pair $(u_i,v_i)$ can be negated together above a fixed $r_i$. Pulling back the two forces gives
```math
f=z-\sum_i\frac{m_i}{u_i v_i^3},\qquad
g=w-\sum_i\frac{m_i}{u_i^3 v_i}.
\qquad\text{(4)}
```
The pullback of $E$ is cut out by $f,g$. Its coordinate ring is free of rank $2^n$ over that of $E$ by the same construction even if $E$ is nonreduced. Thus a finite length upstairs is divided by exactly $2^n$ downstairs. This division preserves the distinction between different signs of the $r_i$.

## 2. Global sections

On $P$ write $\mathcal O(h,k)$ for the tensor product of the pulled-back hyperplane bundles to powers $h,k$. Define
```math
\begin{aligned}
F&=Z\prod_i(U_iV_i^3)
-T^3 S^3\sum_j m_j\prod_{i\ne j}(U_iV_i^3),\\
G&=W\prod_i(U_i^3V_i)
-T^3 S^3\sum_j m_j\prod_{i\ne j}(U_i^3V_i).
\end{aligned}
\qquad\text{(5)}
```
Empty products are one. In the chart $T=S=1$ these are (4) cleared by $\prod u_i v_i^3$ and $\prod u_i^3v_i$, respectively, both units on $P^\circ$. The two bidegrees in projective coordinates are
```math
(h,k)=(n+2,3n),\qquad (l,d)=(3n,n+2).
```
On the two curve factors their degrees are multiplied by $D$. Let $Y$ be the common zero scheme of (5).

## 3. Boundary ideals and properness

All equations below are written in local trivializations. At a point of the smooth surface $P$ a parameter on each factor gives a regular pair of parameters. One may compute finite lengths in the completion, a power series ring in those parameters, since completion leaves a quotient killed by a power of the maximal ideal unchanged.

### Finite points

Suppose $T=S=1$ and some $u_i$ or $v_j$ vanishes. At most one of each can vanish. If the vanishing coordinates have just one index, including $u_i=v_i=0$, only the summand omitting that index survives in each equation. It is nonzero by (2).

If $s=u_i=0$ and $q=v_j=0$ with $i\ne j$, both equations vanish. The $j$-summand in $F$ is a unit times $s$ and the $i$-summand a unit times $q^3$. The other terms are divisible by $s q^3$. In $G$ the corresponding terms are a unit times $s^3$, a unit times $q$, and multiples of $s^3q$. Absorbing the latter multiples into coefficients gives
```math
F=A_1 s+B_1 q^3,\qquad G=A_2 s^3+B_2 q,
```
where $A_1,B_2$ are units. As a matrix on $(s,q)^t$ the determinant is $A_1B_2-B_1 A_2 s^2 q^2$, a unit. The ideal is $(s,q)$ of **length one**. There are $n(n-1)D^2$ points, indexed by ordered pairs and the independent root choices.

### Infinity

If $T=S=0$, both leading products are nonzero, since $Z,W$ and all $U_i,V_i$ are nonzero. If $T=0$ and $S=1$, $F$ requires $v_j=0$ for some $j$. Then $G$ also vanishes. Choose $U_j=1$ and use parameters $t=T$ and $q=v_j$. Divide $F$ and $G$ by the respective units $\prod_{k\ne j}U_k v_k^3$ and $\prod_{k\ne j}U_k^3v_k$. The resulting exact local equations are
```math
\begin{aligned}
F'&=q^3 A-m_j t^3,&
A&=1+a_jt^2-t^3\sum_{k\ne j}\frac{m_k}{U_kv_k^3},\\
G'&=q B-m_j t^3,&
B&=b_j+q^2-t^3\sum_{k\ne j}\frac{m_k}{U_k^3 v_k}.
\end{aligned}
\qquad\text{(6)}
```
Now $G'-F'=q(B-q^2 A)$, and the parenthesis has residue $b_j\ne0$. Hence $q$ belongs to the ideal, and so does $t^3$ since $m_j\ne0$. The reverse inclusion is immediate. The ideal $(q,t^3)$ has **length three** with basis $1,t,t^2$ in the quotient. There are $nD^2$ points of this type.

Interchanging $(T,U,Z,a)$ with $(S,V,W,b)$ and $F$ with $G$ preserves (5). Thus for $S=0,T=1$ the only intersections are at $u_i=0$. Here the residue used above is $a_i\ne0$. These $nD^2$ points each have **length three** as well.

### No common curve

Every boundary point of $Y$ is isolated by the local calculations. Any positive-dimensional irreducible component, given its reduced structure, would therefore be projective and contained in the affine $P^\circ$. Every regular function on an irreducible projective variety over $\mathbb C$ is constant (its image in $\mathbb P^1$ is closed and misses infinity). In particular all the affine coordinates would be constant, a contradiction. Thus $Y$ is zero-dimensional. This proves properness using the same boundary calculation that gives the multiplicity correction.

## 4. Length by bidegree

Here is a derivation of the product intersection formula that also counts singular or multiple zeros. At each common zero the two sections cut out an ideal of finite colength in a regular local ring of dimension two. They form a system of parameters, hence a regular sequence since regular local rings are Cohen–Macaulay. Away from these zeros at least one section is a unit locally. Consequently we have the exact Koszul sequence
```math
0\longrightarrow\mathcal O(-h-l,-k-d)\longrightarrow
\mathcal O(-h,-k)\oplus\mathcal O(-l,-d)\longrightarrow
\mathcal O_P\longrightarrow\mathcal O_Y\longrightarrow 0.
```
Write $C(i,j)=\chi(P,\mathcal O(i,j))$. Cutting by $T=0$ gives
```math
C(i,j)-C(i-1,j)=D\,\chi(B,\mathcal O_B(j)),
```
since the divisor is $D$ disjoint copies of $B$ and the first bundle restricts trivially on each copy. Cutting on $B$ by $S=0$ shows the right side is $D(\chi(B,\mathcal O_B)+Dj)$ for every integer $j$. Cutting by $S=0$ on $P$ gives $C(0,j)=C(0,0)+jD\chi(A,\mathcal O_A)$. These differences use only the section exact sequence for a Cartier divisor and additivity of Euler characteristic. Thus $C(i,j)$ is $D^2ij$ plus an affine linear function. Since $Y$ is finite, $\chi(\mathcal O_Y)$ is its length. Taking the alternating sum gives
```math
\mathrm{length}(Y)
=C(0,0)-C(-h,-k)-C(-l,-d)+C(-h-l,-k-d)
=D^2(hd+kl).
```
Subtracting the boundary lengths and using the free cover of §1 yields
```math
\begin{aligned}
2^n\mathrm{length}(E)
&=D^2\big((n+2)^2+9n^2-n(n-1)-6n\big)\\
&=2^{2n-2}(9n^2-n+4).
\end{aligned}
```
This proves (3), including $n=1$. For the saturation assertion, let $R$ denote the original affine polynomial ring modulo the cleared equations, and $d_0=\prod r_i$. The map $R\to R[1/d_0]$ has kernel the $d_0$-power torsion. It is surjective here because $R[1/d_0]$ is finite dimensional and multiplication by $d_0$ is invertible, so its inverse is a polynomial in that operator by Cayley–Hamilton. This identifies the saturated quotient with the same finite algebra.

## 5. Generic simplicity

We give this additional assertion to distinguish the degree from just an upper bound on the number of starting paths for continuation. Allow complex parameters satisfying (2). Keep the two translation parameters free by putting
```math
\alpha_i=a_i-a_1,\quad \beta_i=b_i-b_1,\quad
Z_0=z-a_1,\quad W_0=w-b_1,
\qquad \alpha_1=\beta_1=0.
```
Over the variables $(\alpha_i,\beta_i)_{i>1},(m_i)_i,Z_0,W_0$ remove the loci of zero radicands. Adjoin
$r_i^2=(Z_0-\alpha_i)(W_0-\beta_i)$.
This gives a smooth variety of dimension $3n$, being finite étale over that open set. The force equations now determine
```math
a_1=\sum_i m_i(Z_0-\alpha_i)/r_i^3-Z_0,\qquad
b_1=\sum_i m_i(W_0-\beta_i)/r_i^3-W_0.
```
Recover all original variables by addition and restrict to (2). These maps and the subtractions above are mutually inverse on schemes. Thus the total solution scheme is smooth, of pure dimension $3n$.

The map to the parameter open set, also of dimension $3n$, has finite fibers by (3). In particular each irreducible component dominates the base by the fiber dimension theorem. The function field extensions are finite separable in characteristic zero. Hence the differential has full rank at the generic point of each component (the relative differentials there vanish). The rank drop locus is closed and of dimension less than $3n$, so its image has closure of dimension less than $3n$. Off that closure every fiber has zero tangent space everywhere, and is reduced by Nakayama's lemma. This proves generic simplicity. The real density argument following (3) applies here too.

## 6. Comparison with the independent count

For the full formal supports in system (11) of [Arustamyan et al.](https://arxiv.org/pdf/2106.11416#page=10), the [supplied mixed-volume result](base/README.md) gives $2^{n-1}(9n^2+n+2)$. Its excess over (3) is
```math
2^{n-2}(9n^2+3n).
```
In particular its ratio to (3) tends to two. On the real positive-distance sheet each nonsource equilibrium has just one positive lift, hence (3) bounds the number of such equilibria under (2). Counting all signed complex lifts does not establish the proposed linear real bound.

## 7. What changes when a center is the origin?

This section is an extension. The preceding theorem does not need it. Take distinct real centers, positive masses, and $a_j=b_j=0$ for one index $j$. If $n=1$, (1) gives $r_j^3=m_j$ and $zw=r_j^2$, a union of curves. Assume $n\ge2$ below. Write $N_n$ for (3).

**Proposition.** The signed scheme is finite. Its length is at most
```math
N_n-18\cdot 2^{n-2},
\qquad\text{(7)}
```
with equality for generic positive masses at any such fixed centers. More precisely, for each of the $2D^2$ boundary points over the central index with exactly one factor at infinity, define $e_P$ below. Then
```math
\mathrm{length}(E)=N_n-18\cdot 2^{n-2}
-2^{-n}\sum_P e_P.
\qquad\text{(8)}
```

First, no irreducible projective curve in the intersection can project nontrivially to $A$. Its image would be all of $A$ by properness and irreducibility, so it would meet the fiber of a branch point $u_i=0$ for any chosen $i\ne j$. Every intersection there has already been shown isolated, including when $S=0$, since $a_i\ne0$. The same reasoning works for $B$. Both projections cannot be constant on a curve. Hence the intersection is still proper. This argument also supplies finiteness in this case without appealing to external finiteness results.

At a point with $T=0,v_j=0$ use (6), and write
```math
H=\sum_{k\ne j}\frac{m_k}{U_k v_k^3},\qquad
K=\sum_{k\ne j}\frac{m_k}{U_k^3v_k},\qquad
R=q^2 H-K.
```
Then $F'=q^3(1-t^3H)-m_jt^3$ and $G'-F'=t^3 q R$. In the complete local ring modulo $F'$, $t$ and $q$ are nonzero divisors. Indeed neither divides $F'$ in $\mathbb C[[t,q]]$ and both are prime there. The same is true of $R$ as a nonzero divisor modulo $F'$ because the intersection is proper and the hypersurface ring is Cohen–Macaulay of dimension one (or $R$ is a unit). For nonzero divisors $a,b$ in a ring $C$, multiplication by $a$ gives an exact sequence
```math
0\longrightarrow C/(b)\longrightarrow C/(ab)\longrightarrow C/(a)\longrightarrow0 .
```
Setting $t=0$ or $q=0$ modulo $F'$ gives length three in each case. Thus the local length is $3\cdot3+3+e_P=12+e_P$, where
```math
e_P=\dim_{\mathbb C}\mathbb C[[t,q]]/(F',R).
```
Use the transposed data for the other infinity. All other boundary contributions are unchanged. The difference from §3 is $9+e_P$ per such point. This gives (8). Here $e_P=0$ precisely when $K(0,0)\ne0$. For each sign choice this residue is a nontrivial linear form in the other masses, with coefficients $1/(U_k(0)^3v_k(0))$, and likewise on the transposed side. Finitely many proper complex hyperplanes cannot cover the positive orthant. This proves the equality assertion.

For clarity, each $e_P$ can be computed by three one-variable orders. In the completion let $Q=q(1-t^3 H)^{1/3}$ with the cube root having constant term one. The change $(t,q)\mapsto(t,Q)$ has identity linear part and is formally invertible. Then $F'=\prod_{\lambda^3=m_j}(Q-\lambda t)$. For $R$ a nonunit, work modulo $R$ and apply the same length additivity to these factors, each a parameter modulo $R$ by properness. The quotient by each factor is the power series ring in $t$, where the length cut by a nonzero series equals its order. Thus $e_P$ is the sum of the orders of $R$ on the three branches $Q=\lambda t$, with $q=\lambda t+O(t^4)$. For a unit all three orders are zero.

**Example of the extra term.** For centers on the real axis at $0,1,4$ and masses $2,1,2$, label the noncentral indices by $p=1,4$. At $T=0,v_j=0$ put $C_p=m_p/(U_p(0)^3 v_p(0))$. These have equal absolute value, each with two possible opposite signs on the same imaginary line. Exactly half of the $D^2$ points satisfy $C_1+C_4=0$, by independent choices of signs. At such a point $U_p^2=1-pt^2$ and $v_p^2=q^2-p$. The summand of $R$ is
```math
C_p\,(1-pt^2)^{-3/2}(1-q^2/p)^{-3/2}(q^2 t^2-1),
```
by combining the fractions, using the series with constant term one in the powers. On $Q=\lambda t$, the constant terms cancel, there is no linear term, and the quadratic coefficient is
```math
-\tfrac32 C_1\big(1+\lambda^2-4-\lambda^2/4\big)\ne0
```
since $\lambda^3=2$. Each affected point therefore contributes $e_P=6$. The transpose is identical. The result is $164-36-16\cdot6/8=116$. With masses $2,3,5$ the two magnitudes differ, giving $128$. Both values are checked separately by [Cartesian elimination](checks/README.md).
