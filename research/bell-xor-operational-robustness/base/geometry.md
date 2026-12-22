# Maximum sets and ranks on the excluded rows

This supplement to [proof.md](proof.md) gives the separate answers for the angle, uniqueness and Hessian conditions. We use its projective correspondence, notation and numbering. The ten seeds with one opposite pair are already handled there. For the others we prove that the number of maxima is four or infinite, and that the Hessian rank is constant on the maximum set of each seed. The finite checks in [hilbert.py](hilbert.py) run as part of [verify.py](verify.py).

## 1. Four maxima from the Gram equations

For seeds 25, 27 and 854 there are at least four distinct projective maxima, using the two strategies per seed from proof §5 and both reflections. None is fixed by reflection, as the presence of a non-axis line is preserved by the maps. They determine distinct first-four tuples since the last line is forced.

For an upper bound let $V_d$ be the polynomials homogeneous of degree $d$ in each of the first four vectors separately. Its basis is indexed by the four sine exponents in $`\{0,\ldots,d\}^4`$. The rows of $G_j m_j=0$ for both parities are equations in $V_1$ for all maximizing tuples. Multiply each equation by every monomial of $V_{d-1}$ and take the span in $V_d$. The following are ranks of the resulting **integer** row matrices reduced modulo 101.

| Seeds | $d$ | Columns | Rank mod 101 | Codimension at most over $\mathbb R$ |
|---|---:|---:|---:|---:|
|25, 27, 854|4|625|621|4|
|23, 300, 6014|2|81|79|2|

Indeed a minor nonzero modulo 101 is nonzero over the reals. To reproduce each row, take each of the 16 matrix rows from [grams.json](base/grams.json), label its entries by the four-bit strings of its parity in increasing order, and add each exponent vector from $`\{0,\ldots,d-1\}^4`$ to those labels componentwise. Use the entries at these new columns, zero elsewhere. Eliminate by largest nonzero column in lexicographic order, normalizing new pivots to one.

Any $d+1$ distinct projective tuples give linearly independent evaluation functionals on $V_d$ after choosing representatives. To separate one point from the others, for each other point choose a slot in which their lines differ. Take a linear factor there vanishing on the other line and nonzero on the chosen one. In each of the other slots include one linear factor nonzero at the chosen point. Multiplying the $d$ resulting multidegree-one polynomials gives the separation. Thus $d+1$ maxima would force codimension at least $d+1$. This rules out a fifth maximum for the first row and independently confirms the one-pair count of the second row. It includes every coordinate chart.

The normalized determinants (proof (2)) on 25, 27 and 854 are respectively $11/27,32/81,1$. For verification use the base tangents $`t_i'=\sqrt{k}\,w_i(\sqrt D)`$ (base checker function 'tangents'). For a rotation mask $r$ of weight zero or two, set $z=x\oplus r$ in each term. The rotated evaluation is
```math
\sum_{x\in E} C_n(x)(-1)^{r\cdot z}k^{|z|/2}\prod_{i:z_i=1}w_i(h)
\pmod{h^2-D}.
```
For a proposed determinant $q$ of an $l$-slot principal submatrix, subtract $qF^l$ from the corresponding determinant of $FK$ and check zero remainder. The other three maxima follow by the stabilizer and reflection. All slots are non-axis for 25 and 27. In 854 exactly slot 4 is an axis at all four maxima, and this becomes physical in 874.

## 2. Four maxima for seed 281

The symmetric blocks are $0,1$ and $2,3$. With doubled coordinates $(x,u)$ and $(z,v)$ the last slot has coefficient vector $(A,B)=(-x-uv,v-uz)$. As in base §3 the squared norm is $1+v^2+2uv(x-z)$. The maximum squared norm exceeds 2. Hence $uv\ne0$. For $t=|x|$, $b=|z|$ maximize
```math
G(t,b)=2-b^2+2\sqrt{1-b^2}\sqrt{1-t^2}(t+b).
```
Base §§3–4 give the unique interior winning magnitudes
```math
y=(\sqrt{10}-1)/3,\quad t=\sqrt{1+y^2}/2,\quad b=(1-2t^2)/t.
```
Equality requires $x,z$ of opposite sign and $uv(x-z)>0$. There are four choices including the independent choice of the sign of $u$. The singleton is forced. These four are related by the stabilizer in proof §5 and reflection (the stabilizer negates $x,z$). For the choice $x=t,z=-b,u,v>0$, $`A<0<B`$, so no line is an axis.

To check the Hessian, the second derivative $G_{tt}$ at this optimum is strictly negative. The first derivative is a positive smooth factor times $1-2t^2-bt$, with negative derivative in $t$ there. For fixed $b$ write $t(b)$ for the smooth maximizing branch from this equation. The function $G(t(b),b)$ is the base rational objective $W_{281}(y)$ under a smooth change with nonzero derivative, since $db/dt=-1/t^2-2$ and $dy/dt=4t/y$. Its second derivative at the maximum is strictly negative by the simple derivative root in base §4. This derivative equals the Schur complement $G_{bb}-G_{bt}^2/G_{tt}$ by differentiating $G_t=0$. Hence the two-dimensional Hessian is negative definite. The transformations to doubled cosines and absolute values are locally nonsingular here. Including the last angle preserves strict curvature, since locally the absolute score on the diagonal is $\sqrt G\cos\delta$, with $\delta$ the deviation from the optimal last line, a smooth angle coordinate.

The two antisymmetric pair directions are separate eigenspaces of $K$ by the two swaps. Their eigenvalues are $1-K_{ij}$. The traces from proof §2 are nonzero. For each pair the trace is the sum of the diagonal evaluations at a line and its perpendicular, which negates both doubled coordinates. With the last slot along $(A,B)$ the two traces are proportional to $2vB$ and $-2xA$, respectively. Thus both remaining directions have nonzero curvature. Isolation and the component lemma complete the count and prove rank five.

## 3. Continuous maxima from unused angle directions

For seed 0, $P=1$, so the maxima form a four-torus and the Hessian has rank one. For the other seeds below the indicated reductions follow by checking the nonzero Walsh support, with $z_i=e^{i\theta_{i+1}}$ as in proof §1.

| Seed | Dependence | Free angles | Rank |
|---:|---|---:|---:|
|3|$`z_1,z_2,z_3`$|1|4|
|831|$`z_1,z_2,z_3`$|1|4|
|15|$`z_2,z_3`$|2|3|
|60|$`z_1 z_2,z_3`$|2|3|

Set the first $k$ physical phases to 1 where $k$ is the number of free angles, absorbing $z_1$ into $z_2$ in 60. This is a section of a surjective linear angle map on tori with fibers of dimension $k$. In this section the first $k$ lines are horizontal. Retain in each Gram matrix just the columns indexed by strings with those first $k$ bits zero. Each resulting matrix has rank $2^{3-k}-1$ on $2^{3-k}$ columns. The known seed witness has exactly those horizontal lines and all other tangents finite and nonzero. Thus the parity-kernel argument of proof §2 on the remaining $4-k\ge2$ slots gives exactly one opposite pair on the section. The full maxima are the two fibers above that pair.

The principal determinant of $K$ in the remaining $5-k$ slots, including slot 4, is $512/625$ for 3 and 1 for the other three seeds, checked as in §1 above. This is exactly the nonsingularity test on the section by (1) of the proof restricted to the remaining angles. The angle map then gives the displayed ranks on entire fibers. Also the free phases can be chosen so all five lines are non-axis. For 15 choose a nonreal $z_1$. For 60, vary the split of the fixed product to avoid either real phase. For all four seeds vary $z_0$ to avoid its being real and to avoid an axis in slot 4, whose angle varies with slope $-1$ in the first half-angle by (1). This proves existence of a maximum with all physical phases nonreal in every transported row.

## 4. Rank from the equality equations

For the last two seeds we need a differential version of the Gram test. For unit representatives write $F_4$ for the evaluation with just slot 4 rotated by $R$. Then
```math
M^2-F^2=F_4^2+\frac1d\sum_{j=0,1}m_j^tG_jm_j .
```
Indeed $F^2+F_4^2$ is the squared norm of the coefficient vector in the last slot. At a maximum all squared terms vanish, including the components of $G_j^{1/2}m_j$ since $G_j$ is positive semidefinite. The left Hessian equals $2M^2 K$. The right is twice a sum of outer products of gradients. The row spaces of $G_j^{1/2}$ and $G_j$ coincide. Since $\partial_{t_4} F_4=-F\ne0$ while the other equations ignore slot 4, we get
```math
\operatorname{rank} K=1+\operatorname{rank}D(G_0 m_0,G_1 m_1).
```
Conversely every simultaneous zero of these Gram equations gives a maximum by taking the forced last line, depending smoothly on the first four. In the equation lists below, a bit mask specifies a multilinear monomial (bit 1 chooses sine). The verifier checks equality of the proposed and Gram row spaces by rational elimination on 16 columns, comparing the ranks of each and their union. Thus the zero sets and the differential ranks agree. Passing to affine charts multiplies homogeneous equations by smooth nonzero factors, harmless on the zero set.

### 301 gives a curve

Write the first four lines as $[a_0:a_1],[b_0:b_1],[c_0:c_1],[d_0:d_1]$. Use lower-case letters $a,b$ for the first two tangents when finite. The following two matrices are homogenized separately in $a,b$ (multiply by $a_0b_0$ before extending to infinity).
```math
C=\begin{pmatrix}2-ab&-a-2b\\2a+b&-2-2ab\end{pmatrix},
\qquad D=\begin{pmatrix}4+ab&2(a-b)\\a-b&1-2ab\end{pmatrix}.
```
The eight equations obtained by multiplying each entry of $C(c_0,c_1)^t$ by each $d_i$, and each entry of $D(d_0,d_1)^t$ by each $c_i$, span the same rank-eight space as the Gram equations. Equivalently we require the two matrix-vector products to vanish. The extra multipliers change no differential rank at a zero because each line has a nonzero component.

In this chart write the determinants as $T$ and $-T$, using $T$ locally for the polynomial
```math
T=2a^2+2b^2+3ab-4+2a^2b^2.
```
There are no real zeros at infinity, since at $a_0=0$ the bihomogeneous expression becomes $2a_1^2(b_0^2+b_1^2)$ and likewise for $b_0=0$. Each matrix has rank exactly one along $T=0$, as its diagonal entries cannot both vanish. Therefore the lines $c,d$ are forced. The real curve $T=0$ is smooth. As a quadratic in $b$ it has positive leading coefficient and discriminant $-16a^4+25a^2+32$ with simple real zeros. Away from a double root in $b$ we have $T_b\ne0$, and at such a double root completing the square gives $T_a\ne0$. It is nonempty, for instance at $(0,\sqrt2)$.

Locally a nonzero pivot in each matrix expresses one line coordinate by a smooth function of $a,b$ and leaves the determinant equation up to a nonzero factor. Indeed normalize the component multiplying the other column to one, solve the pivot equation and eliminate from the second row. Thus the constraints have differential rank three (one coordinate each for $c,d$ and the smooth equation $T=0$), proving rank four for the Hessian throughout. Row 301 has a maximum with all four physical lines non-axis. Take $a=1$, $b=(\sqrt{41}-3)/8$ so $4b^2+3b-2=0$, $c=(2-b)/(1+2b)$ and $d=-(4+b)/(2(1-b))$ in tangent coordinates.

### 857 gives a surface

Use angles $x=t_0-t_1$, $y=t_0+t_1$, $z=t_2+t_3$, $w=t_2-t_3$, an invertible local change. The two equations are
```math
\cos x\cos z+\sin y\sin z=0,\qquad
\sin x\cos w-\cos y\sin w=0.
```
In increasing mask order their positive and negative supports are respectively
$`\{0,3,5,6,9,10\},\{12,15\}`$ and $`\{1,7,8,13\},\{2,4,11,14\}`$ by addition formulas. Their row space is the Gram row space of rank two.

At a zero the first equation has nonzero $z$ derivative unless $\cos x=\sin y=0$. The second has nonzero $w$ derivative unless $\sin x=\cos y=0$. These exceptions cannot occur together. In the first exception the first gradient in $(x,y)$ is $(-\sin x\cos z,\cos y\sin z)$, which has norm one. In the second exception the second gradient in $(x,y)$ is $(\cos x\cos w,\sin y\sin w)$, also of norm one. This proves independence everywhere. Hence the maximum set is a smooth surface and the Hessian has rank three. A point with no physical axis is $x=0,y=\pi/2,z=-\pi/4,w=0$.
