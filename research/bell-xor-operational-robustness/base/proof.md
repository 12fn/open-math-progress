# From the Werner–Wolf maxima to self-tests

## 1. A projective correspondence

We use the value theorem, reductions and certificates in [the base proof](base/proof.md), with its bit order and row numbers. Put
$$
 f_N(u)=(-1)^{\mathrm{bit}_u(N)},\qquad
 \beta_r=\tfrac1{16}\sum_{u=0}^{15} f_N(u)(-1)^{r\cdot u},\qquad
 P_N(z)=\sum_{r=0}^{15}\beta_r\prod_{i=0}^3 z_i^{r_i}.
$$
Here $u,r$ denote four-bit strings with bit 0 least significant, and $r\cdot u$ uses the bits. Write
$$
 Z_N(\theta)=\Re\big(e^{i\theta_0}P_N(e^{i\theta_1},\ldots,e^{i\theta_4})\big).
$$
All angles of $Z$ are taken modulo $2\pi$. We apply [Miller–Shi, Propositions 2–3](https://arxiv.org/pdf/1207.1819#page=3). For an exact qubit self-test the maxima must form a single opposite pair with $\theta_1,\dots,\theta_4$ all outside $\pi\mathbb Z$. Second-order robustness requires in addition an invertible Hessian. These are equivalences. Any positive scaling to normalize the game leaves the tests unchanged.

Let $E$ be the even-weight five-bit strings, $C_N(x)=(-1)^{|x|/2} f_N(x\bmod 16)$ and
$$
 F_N(v)=\sum_{x\in E}C_N(x)\prod_{i=0}^4 v_i[x_i],\quad
 v_i=(\cos t_i,\sin t_i),\quad h_i=e^{it_i}.
$$
By the Walsh expansion in base §1,
$$
 F_N(v)=Z_N(Lt),\qquad
 Lt=\big(-\textstyle\sum_{i=0}^4 t_i,\,2t_0,2t_1,2t_2,2t_3\big).
\qquad\text{(1)}
$$
Indeed the factors $(1\pm h_i^2)/2$ are $h_i\cos t_i$ and $-i h_i\sin t_i$, and taking the real part after including $\bar h_4$ selects precisely $E$. The matrix $L$ is invertible over the reals. Write $M=\max Z_N=\max |F_N|\ge1$ since Walsh inversion gives $P_N((-1)^{u_i})=f_N(u)$.

Consider maximizers of $|F_N|$ on $(\mathbb{RP}^1)^5$, identifying each unit vector with its negative independently. They are in bijection with the maxima of $Z_N$. To see this, choose representatives with $F_N=+M$. Further changes preserving the sign flip an even number of vectors, leaving (1) unchanged modulo $2\pi$. Conversely any preimage of a maximum under $L$ gives these lines. The correspondence and inverse are smooth locally, by choosing signs continuously and using (1). The last four angles determine the first four lines and the first angle determines the remaining line. In fact at a maximum even the four lines alone determine the last, since maximizing a nonzero linear form in a unit vector in absolute value fixes its line. The corresponding phases are
$$
 z_i=h_i^2,\qquad e^{i\theta_0}=\overline{P_N(z)}/M .
$$
Reflection $J:(c,s)\mapsto(c,-s)$ in **every** slot gives exactly simultaneous negation of the five angles of $Z$. A physical angle is in $\pi\mathbb Z$ precisely when its line is a coordinate axis. Thus even one maximum with a physical axis defeats the conjunction of the first two conditions.

At a maximum use the normalized matrix
$$
 K=-\frac{\nabla_t^2 F_N}{F_N}.
$$
This is independent of representative signs. It is positive semidefinite, with the same rank as the full Hessian of $Z_N$ by (1) after choosing positive representatives. Put $R(c,s)=(-s,c)$. For arbitrary nonzero representatives, even unnormalized ones, write $F_{ij}$ for evaluation with slots $i,j$ rotated by $R$ once each. Then
$$
 K_{ii}=1,\qquad K_{ij}=-F_{ij}/F_N\quad(i\ne j).
\qquad\text{(2)}
$$
This follows by differentiation and multilinearity.

A [base map](base/maps.txt) $(n,N,p,a,k,b)$ satisfies
$$
 C_N(x)=(-1)^{b+k\cdot x}C_n((x_{p_i}\oplus a_i)_{i=0}^4).
$$
It sends seed lines $w_i$ to $v_{p_i}[d]=(-1)^{k_{p_i}d}w_i[d\oplus a_i]$. This is a signed permutation of components in each line and a permutation of lines, multiplying the form by $(-1)^b$. It commutes with $J$ on lines since interchanging the two coordinates anticommutes with reflection on vectors. The angle transformation is affine with orthogonal linear part. Hence it preserves the full projective maximum set up to bijection, its conjugate pairs and Hessian ranks, and sends axes to axes. Only the choice of slot $p^{-1}(4)$ to omit from the physical test can affect the answer. Original orbit symmetries always fix slot 4 (base §1), so each verdict applies to the whole original orbit.

## 2. Two ways to certify uniqueness

### A symmetric block argument

For disjoint symmetric blocks of slots, call a tuple diagonal if all lines within each block coincide. **Each connected component of the projective maximum set contains a diagonal tuple.** Indeed the set is compact and its components are closed. In a given component maximize
$$
 \sum_B\left\|\sum_{i\in B}v_i v_i^t\right\|_F^2
$$
over unit representatives. If two lines in a block differ, let their representatives be $v,w$ and set $e=(v+w)/\|v+w\|$, $d=(v-w)/\|v-w\|$, $p=\|v+w\|^2/4$. Then $e,d$ are orthonormal and $0<p<1$. With all other vectors fixed the symmetric slice $H$ satisfies
$$
 H(v,w)=pH(e,e)-(1-p)H(d,d).
$$
Since $|H|\le M$ on unit pairs and the left side has magnitude $M$, one has $H(e,e)=-H(d,d)=H(v,w)$. Replacing $p$ by any $q\in[0,1]$ in the pair
$(\sqrt q\,e+\sqrt{1-q}\,d,\sqrt q\,e-\sqrt{1-q}\,d)$ therefore stays maximizing. This path puts **both** endpoint replacements in the same component. But $vv^t+ww^t=2pee^t+2(1-p)dd^t$ and squared Frobenius norm is strictly convex. At least one endpoint strictly increases the secondary objective, a contradiction.

Consequently if there are finitely many diagonal maxima and each is isolated in the full maximum set, these are all maxima. A nonsingular $K$ gives isolation by the second derivative test. There is also a weaker sufficient test for isolation. At a diagonal maximum take identical representatives for any pair in a block. The trace of its symmetric slice in the basis $(v,Rv)$ is $F_N+F_{ij}=F_N(1-K_{ij})$. If this is nonzero for each such pair, it stays nonzero near the tuple using local continuous representatives. The preceding nonparallel-pair calculation would force trace zero there. Thus nearby maxima must all be diagonal, which gives isolation when the diagonal list is finite.

### One-dimensional Gram kernels

In the notation of base §2, the first four vectors give a product tensor $m_u=\prod_{i<4}v_i[u_i]$. Its two parity restrictions at equality must belong to the respective kernels of $G_0,G_1$, by the positive semidefinite identity there. For seeds $23,300,6014$ both ranks are seven. The respective five-tuples of tangents of known attaining lines are
$$
 (1,1,1,1/2,-1),\quad (1,0,1,-1,-1),\quad (1,1,1,1,1).
$$
Use representatives $(1,t_i')$ for these tangents and call their first-four product $m^*$. Both parity restrictions are nonzero. Thus $m_u=\lambda_{|u|\bmod2}m_u^*$ for any other maximum. Choose two indices $i,j<4$ with nonzero tangents and fix the other bits to zero. The determinant of this $2\times2$ slice vanishes by the product constraint, giving
$(\lambda_0^2-\lambda_1^2)t_i't_j'=0$. The two scalars cannot both vanish. Hence $m$ is proportional to $m^*$ or to $(-1)^{|u|}m^*_u$. A nonzero product tensor determines its factor lines (take each flattening's column space). The last line is forced as in §1. This proves exactly one opposite pair in each case, including all possible zero-component charts.

## 3. Equality on the symmetric diagonals

We use base §§3–4, including the strict comparisons and root isolation there. In particular the winning parameter $y$ in each irrational case is **unique** for the stated reduced problem. Below we use lines, so independently reversing a representative changes nothing. Applying $J$ if needed allows us to take both components of the first repeated line nonnegative.

* **1 and 59520.** All slots form a single symmetric block. The winning squared cosine $y$ lies strictly between 0 and 1, giving just $(\sqrt y,\sqrt{1-y})$ and its reflection.
* **129.** Slots $0,1,2,4$ form the block. For a repeated $(c,s)$ write $u=2cs$, $x=c^2-s^2$. The remaining slot has coefficient vector $(-1-u^2,-2ux)$. Its squared norm is $4-3x^4$. Equality forces $x=0$ and the remaining line to be the first coordinate axis. This gives just the tangent tuple $(1,1,1,0,1)$ and its reflection.
* **14, 2177 and 4110.** The triple is $0,1,4$ and the pair is $2,3$. Put $c=\sqrt{1-y}$, $s=\sqrt y$ on the triple. The pair matrix has entries $a=cA,b=sB,d=cD$ with $m=(A+D)/2$ as follows.

| Seed | $A$ | $B$ | $D$ | $m$ |
|---:|---|---|---|---|
|14|$1+2y$|$4y-3$|$4y-1$|$3y$|
|2177|$-1-2y$|$2y-3$|$4y-1$|$y-1$|
|4110|$1+2y$|$4y-3$|$1+2y$|$1+2y$|

Here $U=c^2m^2$, $V=(a-d)^2/4+b^2$. The winning root has $0<y<1$, $UV>0$, $U'V'<0$ and $b\ne0$. Thus exactly one eigenvalue has largest absolute value. The pair line must be its eigenline, which has both components nonzero. Differentiating $\sqrt U+\sqrt V$ at this interior maximum gives $\sqrt V/\sqrt U=-V'/U'$. The eigenvalue of larger magnitude is
$$
 \lambda=cm+\mathrm{sgn}(cm)\sqrt V=cm(1-V'/U').
$$
A representative is $(b,\lambda-a)$, used below. This fixes the pair uniquely after the triple was chosen.

* **1102.** Take equal lines in slots $0,4$ and in slots $2,3$, with doubled coordinates $(x,u),(z,v)$, respectively (for example $x=c^2-s^2$, $u=2cs$). Slot 1 must be parallel to $(K_0-uv,u+v)$ with $K_0=1-(1+x)(1-z)/2$. If $uv=0$ the squared objective is at most 2, below the optimum. Otherwise $K_0<1$, so the sign term $2(1-K_0)uv$ forces $uv>0$. Apply $J$ to arrange $u,v>0$. As in base §3 put $(x,u)=(\cos\alpha,\sin\alpha)$ and $(-z,v)=(\cos\beta,\sin\beta)$ with both angles in $(0,\pi)$. Set $y=\cos((\alpha+\beta)/2)$, $d=\cos((\alpha-\beta)/2)$. The squared objective is strictly convex in $d$ on $[|y|,1]$ and the lower endpoint scores at most 2. Hence $d=1$ and $\alpha=\beta$, so $x=y$, $z=-y$, $u=v=\sqrt{1-y^2}$. The unique winning $y$ lies in $(135/1000,136/1000)$, making both singleton coefficients nonzero as well.

Thus each listed diagonal set is one opposite pair. We still need isolation in the full space.

## 4. Exact Hessian certificates and isolation

For rational tangents in §2 and for 129 use $(1,t_i')$ in (2). The determinants of $K$ for $23,300,6014$ are $512/625,1/2,1$, respectively. For 129, ordering the block first and slot 3 last gives
$$
 K=\begin{pmatrix}I_4&\mathbf1/2\\ \mathbf1^t/2&1\end{pmatrix}.
$$
Its rank is four by the zero Schur complement. The null vector $(1,1,1,1,-2)$ in this order lies along equal motion of the block coupled to the singleton. Every within-block off-diagonal is zero, so the trace test of §2 applies. Together with the quartic equality in §3 this proves isolation despite singularity.

Here is a short arithmetic certificate for the other six seeds. At the winning $y$ put $t=\sqrt{y(1-y)}$ except for 1102, where $t=\sqrt{1-y^2}$. Use the following unnormalized representatives.

| Seeds | Lines in block order |
|---|---|
|1, 59520|$(y,t)$ in every slot|
|14, 2177, 4110|$(1-y,t)$ on the triple, $(yBU',\,t(m(U'-V')-AU'))$ on the pair|
|1102|$(1+y,t)$ on $0,4$, $(1-y,t)$ on $2,3$, $(y^2-2y-1,4t)$ on slot 1|

For the triple cases these pair representatives multiply $(b,\lambda-a)$ by $sU'$. In 1102 the pair tangents are the half-angle ratios and the singleton coefficients were multiplied by two.

Let $f$ be the primitive parameter polynomial of base §4. It is irreducible over $\mathbb Q$ since $T=M^2\in\mathbb Q(y)$ there and the verified minimal polynomial degree of $T$ is $\deg f$. Let $H$ have diagonal $F_N$ and off-diagonals $-F_{ij}$ as in (2), with these representatives. The entries of $H$ are integer polynomials in $y$ after replacing $t^2$ by its defining polynomial. Indeed every term has an even number of second components, also after rotating two slots. In the triple cases $A-D$ has even coefficients, so $U,V$ are integer polynomials.

The following residues certify $\det H\ne0$. Each row gives an evaluation with $f(y_*)=0$ and the specified $t_*^2$ relation modulo $p$. Evaluate the 16 terms defining $F_N$ for each matrix entry, then take the determinant. If the determinant vanished at the actual root, $f$ would divide the integer polynomial over $\mathbb Q$, hence over $\mathbb Z$ by primitivity. Its residue would vanish at every such evaluation. This argument works even if the degree drops modulo $p$.

| Seed | $p$ | $y_*$ | $t_*$ | $F_N$ | $\det H$ |
|---:|---:|---:|---:|---:|---:|
|1|7|3|1|6|6|
|14|19|11|2|10|8|
|1102|37|7|10|11|31|
|2177|11|2|3|2|2|
|4110|17|11|3|9|11|
|59520|19|4|8|10|14|

Hence each maximum on the diagonal list is isolated, including its reflection by symmetry. The component argument of §2 proves completeness. We now have exactly one pair for all ten seeds in §§2–4. Among them only 129 has singular Hessian. Only 129 and 300 have an axis, in slots 3 and 1 respectively.

## 5. Exclusions and assembly

The following table uses the exact attaining vectors of base §2. For each row in the third column, at least one listed axis is sent by its base map to a physical position ($p_i<4$). The same computation identifies two rows where the axis becomes auxiliary.

| Seed | Axis slots | Physical axis witness for | Sole axis auxiliary for |
|---:|---|---|---|
|0|0,1,2,3,4|0||
|3|0|3, 6||
|15|0,1|15, 105||
|60|0,1|60, 1632||
|129|3|24|383|
|300|1|300, 317|318|
|301|0|301||
|831|0|831, 1647||
|857|0,1|857||

For four more seeds, the following stabilizers in the convention of §1 give two maxima unrelated by reflection. Each sign identity is checked at all 16 entries. By bijectivity and commutation with $J$, these obstructions persist through **every** base map, even if a distinguishing slot becomes auxiliary.

| Seed | Rows excluded | $p$ | $a$ | $k$ | $b$ |
|---:|---|---|---:|---:|---:|
|25|25, 367|24031|0|0|0|
|27|27, 30, 363|42130|0|0|0|
|281|281, 282, 303|01234|15|12|1|
|854|854, 874|01234|17|6|0|

* For 25 the absolute tangent of slot 0 changes from $(\sqrt{11}-\sqrt3)/2$ to $(\sqrt{11}+\sqrt3)/2$.
* For 27 the absolute tangent of slot 1 changes from $\sqrt2-1$ to $\sqrt2+1$.
* For 281 take the attaining strategy of base §3 at the root $y\in(720/1000,721/1000)$ of $3y^2+2y-3$. Slot 0 has doubled cosine $\sqrt{1+y^2}/2>0$. Interchanging components negates this cosine.
* For 854 the last line changes from horizontal to vertical.

All four changes preserve the maximum and change a reflection-invariant quantity. In the last example the two physical tuples must also differ up to reflection, since each forces the last line by §1.

The two tables in this section exclude 24 rows. For the ten unique-pair seeds the remaining rows all pass the physical-angle test. The Hessian calculation excludes 383 alone from second-order robustness among these exact self-tests. The complete classification is in [README.md](README.md).

## 6. Certificate replay

Run from this directory

~~~sh
sh base/run.sh python -B verify.py
~~~

[verify.py](verify.py) replays the [base verifier](base/check.py) against its unmodified data, including the orbit enumeration, sign maps, Gram identities and univariate comparisons. It checks the kernel ranks used above, the rational and modular Hessian calculations, the four stabilizers, axis transport and final partition. The modular first derivatives and $F_N$ residues are included as consistency checks. The equality arguments, divisibility implication and interpretation of the witnesses are paper steps. No numerical root approximation is used for any decision.

### Cross-check in the original Walsh coordinates

[walsh.py](walsh.py) checks the printed tables, including the word counts by summing the original orbit sizes. It also recomputes a score, all five first derivatives and the full Hessian at one exact witness **per original row**, using no five-slot differentiation. Run

~~~sh
sh base/run.sh python -B walsh.py
~~~

Use the representatives from §4 or base §2 in the form $(a_i,\sqrt r\,b_i)$ with polynomial entries in one parameter $X$ and defining equation $f(X)=0$. For rational squared scores use $X=\sqrt D$ and $r=k$ in the convention of [the supplement](geometry.md#1-four-maxima-from-the-gram-equations). For 281 take $X=x$ from the supplement's §2. Substituting $x^2=(1+y^2)/4$ into $3y^2+2y-3=0$ gives $y=3-6x^2$, so the equation in $X$ is $f=3(3-6X^2)^2+2(3-6X^2)-3$. Put $r=1-X^2$. The corresponding $(a_i,b_i)$ are
$$
 (1+X,1),\quad (X+2X^2-1,y),\quad
 (-X^2-y r,y-2X^2+1)
$$
for the first pair, second pair and singleton. Indeed the second doubled angle has cosine $(2X^2-1)/X$ and sine $y\sqrt r/X$.

Compute each physical phase as $(a_i+i\sqrt r\,b_i)^2/(a_i^2+r b_i^2)$, reordering and applying the map. Swapping components acts by $z\mapsto-\bar z$ and changing the sine sign conjugates. Let $D_0$ be the product of the four denominators, $m_s=D_0\beta_s\prod_i z_i^{s_i}$ and $p=\sum_s m_s$. Then $|p|^2=M^2 D_0^2$ and the global phase is $\bar p/(M D_0)$. With $q_s=(1,s_0,s_1,s_2,s_3)^t$, the gradient and negative Hessian of $Z_N$, both multiplied by $M D_0^2$, are
$$
 -\sum_s \Im(\bar p m_s) q_s,\qquad
 \sum_s \Re(\bar p m_s) q_s q_s^t.
$$
The verifier uses arithmetic modulo $f$ with $(i\sqrt r)^2=-r$. It clears the rational function for $M^2$ from the base proof and checks zero remainders for the score identity and the gradient. A polynomial coprime to $f$ is nonzero at the chosen parameter by Bézout's identity. This checks the denominators, physical-axis status at the witness and a principal minor at the stated rank. All principal minors one order higher vanish when that order is at most five. This suffices for a positive semidefinite matrix since a Gram matrix of larger rank would have that many independent Gram vectors. The transfer from one witness to **every** maximum uses the arguments here and in [geometry.md](geometry.md).

### All signed stabilizers

As an additional check, run `sh base/run.sh python -B stabilizers.py`. For every seed [stabilizers.py](stabilizers.py) tries the 120 permutations $p$ and all 16 even masks $a$ of §1 with $N=n$. The sign at zero determines $b$. Values at the four basis masks $16+2^i$ of the even subspace determine $k$ uniquely with bit 4 zero. Check the sign identity at every even mask and include also the complementary $k$, giving the reflected action. This enumerates all signed component permutations of this form up to irrelevant vector signs.

For these 10,196 maps combined, compare the doubled phases in all five slots using the same rational expressions as in the Walsh check. Cross-multiplication gives zero remainders for equality or a coprime difference in at least one component for inequality, after removing the common positive square root from the imaginary parts. Every projection omitting one slot is injective on the resulting tuples, as predicted in §1. For the finite maximum sets the orbit of the supplied witness always achieves the full count from the proof. For the continuous sets this check gives finite subsets only.

## 7. The flat direction in physical coordinates

Rows 318 and 383 have the same opposite pair of maximizing angles, represented by $\theta_*=-\frac\pi2(1,1,1,1,1)$. To see the contrast in curvature directly, put $d=(0,1,1,1,-1)$. Grouping Walsh terms by $s_0+s_1+s_2-s_3$ gives
$$
 \begin{aligned}
 Z_{318}(\theta_*+h d)&=2\cos h,\\
 Z_{383}(\theta_*+h d)&=\tfrac94\cos h-\tfrac14\cos(3h)
                       =3\cos h-\cos^3 h .
 \end{aligned}
$$
At zero these attain the certified bound 2. For 383 the loss is $(1-\cos h)^2(2+\cos h)$, asymptotic to $3h^4/4$. Thus $d$ spans the Hessian kernel by semidefiniteness and rank four.

In fact the best power in a local **angle-distance** bound by a constant times a power of the score loss here is $1/4$. For the upper bound on distance, work near a maximum in seed 129 using representatives of fixed sign. Write the four block angles as their mean plus deviations summing to zero. For fixed mean and singleton the first derivative in deviations vanishes at zero deviations by symmetry. There the negative Hessian of $|F|$ restricted to deviations is positive definite at the maximum by §4, hence uniformly positive nearby by continuity. Taylor's formula bounds the loss relative to zero deviations below by a positive constant times their squared norm. With zero deviations and mean $t$, the score in absolute value locally is $\sqrt{4-3\cos^4(2t)}\cos\delta$, where $\delta$ is displacement from the smoothly optimizing singleton line. Its loss from 2 bounds below a positive constant times $|t-t_*|^4+\delta^2$ since $\cos(2t)$ has a simple zero at the maximizing mean $t_*$. These are smooth local coordinates with smooth inverse, also after the signed map and (1), so the total loss controls the fourth power of distance. The straight line above precludes any exponent larger than $1/4$. This extra statement concerns the angle objective. The self-testing decisions only use the Miller–Shi criteria.
