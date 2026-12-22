# Equilibria in polynomial external fields

## Statement

Work over $\mathbb C$. For $n\ge 1$, index the sites by $1\le i\le n$ and assume
```math
\Delta=\prod_i m_i a_i b_i\prod_{i<j}(a_i-a_j)(b_i-b_j)\ne0.
```
Let $p_i>q_i\ge1$ be relatively prime integers in each pair, and put
```math
e_i=p_i/q_i,\quad c_i=p_i-q_i,\quad s_i=c_i/q_i=e_i-1,\quad
S=\sum_i s_i,\quad E=\sum_i e_i,\quad Q=\prod_i q_i.
```
Take two complex polynomials $F,G$ in $z,w$ of total degree $d\ge1$ each. Their homogeneous terms $F_d,G_d$ of degree $d$ have no common zero in $\mathbb P^1$. At each site assume that the polynomials defining
```math
l_i=\deg_w F(a_i,w),\qquad h_i=\deg_z G(z,b_i)
```
are nonzero, with both degrees in $`\{d-1,d\}`$. In $\mathbb A^2\times(\mathbb G_m)^n$ consider the scheme $X$ given by
```math
r_i^{q_i}=(z-a_i)(w-b_i),\qquad
(F,G)=\sum_i m_i r_i^{-p_i}(z-a_i,w-b_i).
\qquad\text{(1)}
```
In particular $z,w$ are independent and may be zero. All choices of the distance variables count.

**Theorem.** For every allowed input the scheme is finite and its length, the dimension of its coordinate algebra or equivalently the sum of its local lengths, is
```math
\boxed{N=Q\left[d^2+E^2-\sum_i s_i^2+\sum_i e_i(l_i+h_i)\right].}
\qquad\text{(2)}
```
On each nonempty degree pattern the generic fiber is simple. In fact at any admissible input a generic change of the two constant coefficients alone gives $N$ distinct points. The family is finite locally free on each pattern, as shown in [a second proof by scaling](continuation.md).

There are four patterns. If the coefficient of $w^d$ in $F$ is nonzero all $l_i=d$, and if zero all $l_i=d-1$ by hypothesis. Likewise for $z^d$ in $G$. The four possibilities are realized for any sites, e.g. by
```math
F=z^d+u w^d+w^{d-1}+C,\qquad G=w^d+v z^d+z^{d-1}+D,
\qquad u,v\in\{0,2\}
```
with generic constants. The leading matrix on $(z^d,w^d)$ has determinant $1-uv\ne0$. For $d=1$ choose constants avoiding zero restrictions. Each stratum is a principal open set in an affine space after setting the requisite pure coefficients to zero. All remaining conditions are nonvanishings, including the binary resultant and the coefficients of the specified restricted degrees. In particular each stratum is smooth and irreducible.

## 1. Product of two root curves

We give a direct intersection proof on each individual fiber. The construction follows [the supplied mixed-power proof](base/proof.md) and has a Newtonian predecessor in [Zzzaurak's note 909362](https://lefttosolve.com/api/desk/board?problem=arxiv-2106.11416&since=909361). We use the same pole allowance $d$ at both infinities in both rows. This introduces an intersection where both coordinates are infinite as well as an extra contribution in a row of lower restricted degree.

Let $A$ be the smooth projective curve obtained by normalizing the $z$-line $\mathbb P^1$ after adjoining $u_i^{q_i}=z-a_i$ for all $i$. The finite chart with these relations is free of rank $Q$ by successive monic division. It is smooth since away from the site fibers the root derivatives are units, and over $a_i$ one uses $u_i$ as parameter and solves for all other roots with unit derivatives. The same facts hold for each initial segment of the list. Inductively the chart is integral. Before adding $u_i$, at any point above $a_i$ the function $z-a_i$ is a uniformizer, so the next extension has degree $q_i$ by Eisenstein (or is trivial for $q_i=1$). Freeness embeds the affine ring in the resulting generic field. Hence this smooth chart is exactly the normalization over the affine line. Write $A_i$ for the reduced fiber over $a_i$. It has $Q/q_i$ points, each of index $q_i$, including when $q_i=1$.

Put $L=\mathrm{lcm}_i q_i$, $\lambda_i=L/q_i$. At any point above infinity the pole order of $z$ is divisible by every $q_i$. It is at most $L$, since over the completed base $\mathbb C((x))$, $x=1/z$, all roots lie in $\mathbb C((x^{1/L}))$ by the expansions
```math
u_i=\zeta_i x^{-1/q_i}(1-a_i x)^{1/q_i},\qquad \zeta_i^{q_i}=1.
```
Indeed the completion at that point is generated over the completed base by the images of the roots, since the generated finite extension is complete and contains the dense function field. Thus the index is $L$. The sum of the indices is $Q$ since the residue fields are complex, so $A_\infty$ reduced has $Q/L$ points. At any such point choose a parameter $t$ and write
```math
z=t^{-L}Z,\qquad u_i=t^{-\lambda_i}U_i
\qquad\text{(3)}
```
with units $Z,U_i$. Use the analogous curve $B$ with $w,b_i,v_i$, and write $P=A\times B$. Remove the site and infinity fibers on both factors to get the affine open $P^\circ$.

On this open set $r_i=u_i v_i$ realizes the distance relations. Conversely on their scheme in the ambient space of (1), all $z-a_i,w-b_i$ are units. Adjoin $u_i^{q_i}=z-a_i$ and set $v_i=r_i/u_i$. These inverse constructions exhibit $P^\circ$ as a finite free étale cover of rank $Q$ by monic division and the unit derivatives. After imposing the two forces this still holds by base change. The resulting equations upstairs are
```math
f=F-\sum_i m_i u_i^{-c_i}v_i^{-p_i}=0,\qquad
g=G-\sum_i m_i u_i^{-p_i}v_i^{-c_i}=0.
\qquad\text{(4)}
```
The coordinate algebra upstairs is a free module of rank $Q$ over that of $X$. Thus finite dimension upstairs implies finite dimension downstairs, and the upstairs length is $Q\mathrm{length}(X)$ even for nonreduced algebras.

## 2. Compactification

Set
```math
D_A=dL A_\infty+\sum_i c_i A_i,\qquad H_A=dL A_\infty+\sum_i p_i A_i
```
and likewise on $B$. Denote by $\mathcal L(I,J)$ the tensor product of the pullbacks of the divisor line bundles from the two factors. The polar divisors are bounded by the indicated divisors for
```math
f\in H^0(P,\mathcal L(D_A,H_B)),\qquad
g\in H^0(P,\mathcal L(H_A,D_B)).
```
Indeed the negative root powers have poles only at site fibers and vanish at their respective infinities, and the polynomial degrees bound both pole orders there by $dL$. Multiplying by local equations of the allowed poles gives regular representatives, even at intersections of the fibers. On either curve the degrees are
```math
D=Q(d+S),\qquad H=Q(d+E).
```
Let $Y$ be the common zero scheme of these sections. We compute all its boundary lengths in the completed local rings $\mathbb C[[x,y]]$ of the product. Finite colength in the completion gives the same finite colength in the local ring, by faithful flatness and equality of the quotients by powers of the maximal ideal.

### 2.1. Finite coordinates

At a boundary point with both coordinates finite, at least one root vanishes, and at most one per factor. If just one index occurs, on either or both factors, clearing the site poles leaves the corresponding summand a unit and all other terms zero in the residue field in each row. This uses $c_i,p_i>0$ and $m_i\ne0$.

At $A_i\times B_j$ for $i\ne j$, take $x=u_i$, $y=v_j$. Absorb all regular terms into $R,T$. The representatives are
```math
x^{c_i}y^{p_j}R-m_i v_i^{-p_i}y^{p_j}-m_j u_j^{-c_j}x^{c_i},\qquad
x^{p_i}y^{c_j}T-m_i v_i^{-c_i}y^{c_j}-m_j u_j^{-p_j}x^{p_i}.
```
As combinations of $(x^{c_i},y^{c_j})$, assign the $R$ term to the first column and the $T$ term to the second. The coefficient matrix reduces to a diagonal matrix with nonzero entries $-m_j u_j^{-c_j},-m_i v_i^{-c_i}$ since $p_i>c_i,p_j>c_j$. Thus the ideal is $(x^{c_i},y^{c_j})$, of length $c_i c_j$ by the monomial basis.

### 2.2. One infinity

At $z=\infty$ with $w$ finite away from the sites the residues after clearing are $Z(0)^d$ times $F_d(1,0),G_d(1,0)$. At least one is nonzero. At $A_\infty\times B_j$ use (3) and $y=v_j$, so $w=b_j+y^{q_j}$. Abbreviate $p=p_j,c=c_j,q=q_j$, and put
```math
k=dL+\lambda_j c=L(d+s_j),\qquad \delta=d-h_j\in\{0,1\}.
```
Since $\lambda_j p=k+L-dL$, the representatives after multiplication by $t^{dL}y^p,t^{dL}y^c$ are
```math
f_0=y^p C-A_0 t^k,\qquad
g_0=t^{\delta L}\big(y^c D_0-B_0 t^{k+(1-\delta)L}\big)
=t^{\delta L}g_1.
\qquad\text{(5)}
```
Here $A_0=m_j U_j^{-c}, B_0=m_j U_j^{-p}$ are units, and $C,D_0$ are the remainders of (4) with index $j$ omitted, multiplied by $t^{dL},t^{h_j L}$ respectively. To see regularity of $D_0$ when $h_j=d-1$, note that the coefficient of $z^d$ in $G$ is identically zero. Thus $\deg_z G\le h_j$ in either case. The other force terms after omission vanish at $t=0$, even for $h_j=0$. The residue of $D_0$ is $Z(0)^{h_j}$ times the nonzero coefficient of $z^{h_j}$ in $G(z,b_j)$. Similarly $C$ is regular, with residue $Z(0)^d F_d(1,0)$, a unit when $\delta=1$ by the leading-form hypothesis.

On $(t^k,y^c)$ the pair $(f_0,g_1)$ has matrix
```math
\begin{pmatrix}
-A_0 & y^q C\\
-B_0 t^{(1-\delta)L} & D_0
\end{pmatrix}.
```
Its determinant is a unit. This gives length $kc$ if $\delta=0$. If $\delta=1$, in $R=\mathbb C[[t,y]]/(f_0)$ the element $t$ is a nonzerodivisor, since $f_0$ reduces to $y^p$ times a unit modulo the prime $t$. Indeed $t u=f_0 v$ forces $t\mid v$ and cancellation gives $u\in(f_0)$. There is an exact sequence
```math
0\longrightarrow R/(g_1)\xrightarrow{\ \cdot t^L\ }R/(t^L g_1)
\longrightarrow R/(t^L)\longrightarrow 0.
```
The last quotient has length $Lp$ since $k\ge L$ and $C$ is a unit, so $(f_0,t^L)=(y^p,t^L)$. Thus at each point the length is
```math
kc+(d-h_j)Lp_j.
\qquad\text{(6)}
```
Swapping $z,w$, the two equations and the site coordinates gives $kc+(d-l_j)Lp_j$ at $A_j\times B_\infty$, with no other intersection at a single infinity.

### 2.3. Both infinities

Use parameters $t,u$ with $z=t^{-L} Z(t)$, $w=u^{-L} W(u)$. Multiply both rows by $t^{dL}u^{dL}$. Their initial forms of lowest total degree are
```math
F_d(Z(0)u^L,W(0)t^L),\qquad G_d(Z(0)u^L,W(0)t^L).
```
A degree-$`j`$ monomial gives order $(2d-j)L$ before any higher unit terms. Every cleared inverse-power summand has order greater than $2dL$. The displayed forms of degree $dL$ are nonzero and relatively prime because every nonzero pair $(t,u)$ maps to a nonzero pair and binary forms split over $\mathbb C$.

For clarity, two series with relatively prime homogeneous initial forms $P_a,Q_b$ of positive degrees $a,b$ have intersection length $ab$. Indeed, in a representation $H=U f'+V g'$ of a nonzero ideal element, if the terms of smallest order cancel, the corresponding initial forms of $U,V$ are $(TQ_b,-TP_a)$ by coprimality. Subtract $T(g',-f')$ from the coefficient pair. This raises the minimum order of the products, bounded above by the order of $H$. Thus the initial ideal is generated by $P_a,Q_b$. The associated graded quotient has Hilbert series $(1-X^a)(1-X^b)/(1-X)^2$, by the homogeneous regular sequence (coprimality makes the second a nonzerodivisor modulo the first). Its total dimension is $ab$, also the local length since vanishing of a graded piece forces the corresponding maximal ideal power in the quotient to vanish by Nakayama. Hence each intersection at two infinities has length $(dL)^2$.

## 3. Length on every fiber

Every boundary intersection is isolated by §2. A positive-dimensional irreducible component of $Y$ would therefore be projective and contained in the affine open $P^\circ$. This is impossible since each regular function on an irreducible reduced projective variety is constant (its image in $\mathbb P^1$ is closed and misses infinity). Apply this to affine coordinates on the reduced component. Thus $Y$ is finite and so is $X$ by §1.

At a common zero the two sections in a local frame form a system of parameters in a regular local ring of dimension two, hence a regular sequence by Cohen–Macaulayness. Elsewhere one is a unit. Their Koszul complex resolves $\mathcal O_Y$, with successive terms
```math
\mathcal L(-D_A-H_A,-H_B-D_B),\qquad
\mathcal L(-D_A,-H_B)\oplus\mathcal L(-H_A,-D_B),\qquad
\mathcal O_P .
```
For effective $I,J$ of degrees $i,j$ on $A,B$ respectively,
```math
\chi(\mathcal L(-I,-J))=\chi(\mathcal O_P)-j\chi(\mathcal O_A)-i(\chi(\mathcal O_B)-j).
```
Indeed subtract the horizontal fibers for $J$ one at a time, with restriction a trivial line on $A$, then the vertical fibers for $I$, with restriction $\mathcal O_B(-J)$ up to a constant line. Use the restriction exact sequences, including for repeated fibers, and the decrease by one in curve Euler characteristic upon subtracting a point. Taking the alternating sum gives
```math
\mathrm{length}\,Y=\chi(\mathcal O_Y)=(D+H)^2-2DH=D^2+H^2.
```
For finite crossings the number of points per ordered pair $i\ne j$ is $(Q/q_i)(Q/q_j)$. For a single infinity and index $i$ it is $(Q/L)(Q/q_i)$ in each orientation. For two infinities it is $(Q/L)^2$. Therefore the three boundary totals **divided by** $Q^2$ are respectively
```math
S^2-\sum_i s_i^2,\qquad
\sum_i\big[2(d+s_i)s_i+(2d-l_i-h_i)e_i\big],\qquad d^2 .
```
The remaining length upstairs equals $Q\mathrm{length}\, X$ by the free cover. Consequently
```math
\begin{aligned}
\mathrm{length}\, X/Q
&=(d+S)^2+(d+E)^2-(S^2-\textstyle\sum_i s_i^2)\\
&\quad -\sum_i\big[2(d+s_i)s_i+(2d-l_i-h_i)e_i\big]-d^2\\
&=d^2+E^2-\sum_i s_i^2+\sum_i e_i(l_i+h_i).
\end{aligned}
```
This calculation uses no transversality or genericity in the finite chart. In particular all multiplicities are included.

## 4. Simplicity by constant shifts

Fix all data except shifts $(C,D)$ added to $F,G$. The admissible shifts form a nonempty open plane subset $U$ containing $(0,0)$, since only degree-zero restrictions could become zero. Before imposing the two forces the distance scheme is smooth of pure dimension two by the unit root derivatives. On it the force equations solve uniquely for $C,D$ as regular functions. The total solution scheme over $U$ is the corresponding open subset of this smooth surface, by substitution on coordinate rings. Its morphism to $U$ has finite fibers by §3. Each component therefore dominates $U$ by the fiber dimension theorem. The induced function field extensions are finite separable in characteristic zero. Relative differentials thus vanish at each generic point and the differential has rank two there. The closed locus of smaller rank has dimension at most one, as does the closure of its image. Outside that closure each fiber has zero tangent space at every point, so its local maximal ideals vanish by Nakayama. This proves the assertion about constant shifts.

The same argument applies to the whole stratum. The ambient distance scheme before imposing the forces and before selecting the constants is étale over an open in the space of all remaining parameters and $z,w$. Solve for the two omitted constants and impose the stratum conditions. The resulting smooth total scheme has the dimension of the stratum and finite fibers. Hence there is a dense Zariski open of simple fibers on each pattern. Alternatively [the scaling proof](continuation.md) proves the closedness of the bad parameter locus and exhibits simple fibers with explicit limiting data.

## 5. Scope of the hypotheses

* At $d=1$, the identity field has $l_i=h_i=0$ by the site hypotheses. Two nonzero cross coefficients add $2QE$. In particular the two-site list $3/2,2$ gives $24,31,38$ as the number of cross coefficients goes from zero to two.
* The leading-form condition matters for the **degree**. With one site $(1,1)$ write $x=z-1,y=w-1$ and let $F=G=x+y$, $m=1$. Here $l=h=1$ but the leading forms coincide. Since $x,y,r$ are units, the force ideal is equivalent to $x=y,\ 2r^p=1$. Together with $x^2=r^q$ this gives length $2p$, whereas (2) would give $4p$.
* Simplicity need not follow by varying the mass at **every** fixed field. Again use one site $(1,1)$, now with $F=x+y, G=-x+3y$. These leading forms are independent, and $l=h=1$. For $H=m/r^p$ elimination of $y$ gives
  ```math
  y=(H-1)x,\qquad (H-2)^2=0,\qquad (H-1)x^2=r^q.
  ```
  Indeed the second force becomes $[-1+(3-H)(H-1)]x=0$. For any $m\ne0$, the equation $H=2$ has $p$ distinct nonzero roots, each doubled in the displayed algebra. Over each double root the last equation gives two simple lifts in $x$ by the unit derivative (or formal implicit function theorem). There are $2p$ points each of length two. The mass ratios are unrestricted in the generic-field result of [the second proof](continuation.md).
* Allowing a zero restriction can destroy finiteness. With one site $(1,1)$ take $(F,G)=(x,y)$ and $m=1$. Then $r=1, xy=1$ gives a whole curve.

### Further finiteness observation

Even without the leading-form condition, the other degree and site hypotheses suffice for finiteness alone. Suppose the solution scheme had positive dimension. Its reduction would contain an integral affine curve, for example by Noether normalization and taking an irreducible component over a line. Work on its smooth complete model. At any place where both coordinates are finite all $r_i$ are finite. No $r_i$ can vanish. Indeed if just one vanishes, the two corresponding force terms must be regular but their product is $m_i^2 r_i^{q_i-2p_i}$, with a pole. If two vanish, necessarily $z=a_i,w=b_j$ in the residue field with $i\ne j$. The two vectors $(z-a_k,w-b_k)$ for $k=i,j$ are linearly independent there, so their multipliers must both be regular, impossible. Distinctness excludes more indices.

Where $z$ has a pole and $w$ specializes to $b_j$, cancel the $j$ term in $G-\frac{w-b_j}{z-a_j}F$ using (1). Every remaining multiplier vanishes there because its squared distance has a pole, and the remaining vector components after subtraction are regular. Yet division of the left side by $z^{h_j}$ gives a nonzero residue, the leading restricted coefficient. Indeed $\deg_z G\le h_j$ and the subtracted term vanishes after division since $h_j\ge d-1$ and $w-b_j$ vanishes. This excludes the place, and likewise with the roles reversed. At any other infinite position all squared distances have poles. Hence each $r_i^{-1}$ is regular everywhere on the complete curve and thus constant, necessarily nonzero. If the positions were constant too, all affine coordinates on the curve would be constant. Thus the positions vary along a hyperbola $(z-a_i)(w-b_i)=c\ne0$ for a fixed $i$, with dense image there since all roots are constant. On this hyperbola $F$ equals the affine polynomial $\sum_k m_k r_k^{-p_k}(z-a_k)$ in $z$. Their difference is divisible by $(z-a_i)(w-b_i)-c$, by primality of that polynomial. For $d\ge2$, restriction to $z=a_i$ gives degree at most $d-2$ in $w$ (or a zero polynomial), contrary to the hypothesis. For $d=1$ the difference is identically zero, and similarly $G$ equals the affine force in $w$. If $n=1$, $F(a_i,w)$ is then zero. If $n\ge2$, two distinct such hyperbolas cannot share a dense curve since their irreducible defining polynomials are not associates. This is a contradiction in all cases.
