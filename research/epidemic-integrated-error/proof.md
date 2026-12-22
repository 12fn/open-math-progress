# A two-node counterexample and the exact integrated error

## Statement and conventions

The authors of the conjecture stated in 2021 that it fails ([Chaos 31, 063115](https://doi.org/10.1063/5.0048779), p. 063115-9). This file gives an example without self-infection, its exact limit, and a formula for networks with equal row sums. Part I is the part proved in Lean. [every-network.md](every-network.md) treats general networks.

The target is [B. Prasse and P. Van Mieghem, *J. Math. Biol.* 81 (2020), §6.3, Conjecture 1](https://doi.org/10.1007/s00285-020-01542-6). We use the displayed integral, Euclidean norm in space and ordinary integration in time. Write it as $`I(r)`$ with $`r=R_0`$. The prediction is $`I(r)\to0`$ under Assumptions 1–3 for the approximation (20). We give a sequence with $`I(r)\to3/8`$. Part I suffices for a counterexample, including finiteness. Part II evaluates the limit. Part III gives a generalization.

## I. A lower bound valid for every $`r>1`$

**Rates and equilibrium.** Put $`\epsilon=r-1`$, $`a=\epsilon/r`$ and take
```math
S=I_2,\qquad B=r\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
v(0)=(a,0)^\top .
```
In (1) the diagonal zeros come from the adjacency matrix. All underlying rates $`\tilde\beta_{ij}`$ can equal $`r`$. The effective matrix $`S^{-1}B`$ has eigenvalues $`r,-r`$ and unit principal eigenvector $`(1,1)^\top/\sqrt2`$. Thus $`R_0=r`$. For the sequence convention of §3 take $`r_n=1+1/(n+1)`$ for $`n\ge0`$. The curing rates stay one. The infection matrices are symmetric, nonnegative and irreducible, and so is the limit $`B(1)`$, of spectral radius one. The matrix 2-norm of the difference from the limit is $`r-1`$ since the swap is orthogonal. This verifies Assumptions 1 and 3.

Writing $`v=(x,y)^\top`$, equation (1) reads
```math
x'=-x+r(1-x)y,\qquad y'=-y+r(1-y)x .
```
Subtraction gives $`(x-y)'=-(1+r)(x-y)`$. Any equilibrium has $`x=y`$ and then $`x(\epsilon-rx)=0`$. Thus $`v_\infty=(a,a)^\top`$ is the unique positive equilibrium and $`0<a<1`$. The initial state is componentwise between zero and $`v_\infty`$ inclusive with one positive entry, as required by Assumption 2.

**Existence.** The polynomial field is locally Lipschitz. On either lower face of $`[0,a]^2`$ the corresponding derivative is nonnegative, and on either upper face it is at most $`-a+r(1-a)a=0`$. For clarity, composing the field with coordinatewise clipping to the box gives a globally Lipschitz field. Along its solution, the squared distance to the box has derivative twice the sum of each coordinate's signed excess over its clipped value times its derivative. Each term is nonpositive by the face inequalities. The distance starts at zero and remains zero. This gives the unique global forward solution of the original system.

**Approximation.** The projection fraction in (19) is $`a^2/(2a^2)=1/2`$, so $`\Upsilon(0)=\mathrm{artanh}(0)=0`$. The slope is $`w=(r-1)\sum_i\delta_i(x_1)_i^2=\epsilon`$. Equation (20) therefore gives
```math
v_{\rm apx}(t)=a q(t)(1,1)^\top,\qquad
q(t)=\tfrac12(1+\tanh(\epsilon t/2))=\frac1{1+e^{-\epsilon t}}.
```
In particular $`q'=\epsilon q(1-q)`$ and $`q(0)=1/2`$.

**Projection.** Since $`x-y=a e^{-(1+r)t}`$, the absolute projection of the error onto $`(1,-1)^\top/\sqrt2`$ is $`a e^{-(1+r)t}/\sqrt2`$. Dividing by $`\|v_\infty\|_2=\sqrt2\,a`$ yields
```math
E_r(t):=\frac{\|v(t)-v_{\rm apx}(t)\|_2}{\|v_\infty\|_2}
\ \ge\ \tfrac12 e^{-(1+r)t}.
```
This works for any approximation with equal coordinates. For each fixed $`T>0`$,
```math
\int_0^T E_r(t)\,dt\ge\frac{1-e^{-(1+r)T}}{2(1+r)}
\longrightarrow \frac{1-e^{-2T}}4>0
```
where the arrow refers to the right-hand side. Taking $`T\to\infty`$ first gives $`I(r)\ge1/[2(1+r)]`$ and hence $`\liminf_{r\downarrow1} I(r)\ge1/4`$.

**Finiteness.** Use the mean and half difference in endemic units,
```math
m=(x+y)/(2a),\quad d=(x-y)/(2a)=\tfrac12e^{-(1+r)t}.
```
Addition of the equations gives
```math
m'=\epsilon[m(1-m)+d^2],\quad m(0)=1/2,\qquad
E_r(t)=\sqrt{(m-q)^2+d^2}.
```
The box bound gives $`m\le1`$, so $`m`$ is nondecreasing. Hence $`(1-m)'\le-(\epsilon/2)(1-m)`$, giving $`0\le1-m\le e^{-\epsilon t/2}/2`$. Also $`0\le1-q\le e^{-\epsilon t}`$. Thus $`E_r\le(1-m)+(1-q)+d`$ is integrable for each $`r>1`$.

**Scope.** In the paper's orthogonal decomposition (17), $`\xi(0)=(a/2,-a/2)^\top`$. Its norm divided by $`(r-1)^p`$ is $`(r-1)^{1-p}/(\sqrt2\,r)`$, unbounded for every $`p>1`$. This fails the extra premise of Theorem 3. That theorem bounds an instantaneous error uniformly in time. It does not assert the integral limit. The time-averaged numerical statistic of §6 also differs from the integral in the conjecture. The seed $`(a,0)`$ lies on the boundary of the admissible box. Seeds in the interior fail too, by Part IV.

## II. Why the limit is larger than the projection bound

Set $`h=m-q`$. Then
```math
h'=\epsilon(1-m-q)h+\epsilon d^2,\qquad h(0)=0.
```
Variation of constants gives $`h\ge0`$. Since $`m,q\ge1/2`$, it gives $`h\le\epsilon\int_0^t d^2\,ds\le\epsilon/[8(1+r)]`$. The mean error tends uniformly to zero but has nonvanishing area. Indeed
```math
\frac{d}{dt}\log(m/q)=\epsilon\left(-h+\frac{d^2}{m}\right).
```
Both endpoint log ratios vanish, at zero by the initial condition and at infinity by the bounds in Part I. Integrating at fixed $`r>1`$ gives
```math
\int_0^\infty h\,dt=\int_0^\infty \frac{d^2}{m}\,dt
\ \longrightarrow\ \int_0^\infty \tfrac12 e^{-4t}\,dt=\tfrac18.
```
Here $`m=q+h\to1/2`$ at fixed $`t`$, and $`d^2/m\le e^{-4t}/2`$, so dominated convergence applies. Finally
```math
0\le h+d-\sqrt{h^2+d^2}\le\min(h,d)\le e^{-2t}/2 .
```
The minimum tends pointwise to zero. Another application of dominated convergence proves
```math
\boxed{\lim_{r\downarrow1} I(r)=\tfrac14+\tfrac18=\tfrac38.}
```
On any fixed interval $`[0,T]`$ the deviation from the transverse integral is at most $`T\epsilon/[8(1+r)]`$. Thus extending a fixed-time calculation by first taking the threshold limit and then sending $`T`$ to infinity would lose $`1/8`$.

## III. An exact formula for symmetric networks of equal row sum

The following result uses ordinary analysis. It gives a criterion for omitting the initial transient within this class, including seeds whose size relative to equilibrium tends to zero.

**Theorem.** Fix $`N\ge2`$, $`S=I`$, and put $`B=rP_r`$ where $`P_r`$ is symmetric, nonnegative, irreducible and stochastic (each row sums to one), with $`P_r\to P`$ irreducible as $`r\downarrow1`$. Write $`\mathbf1`$ for the all-ones vector. Let $`v(0)=a z_r`$, $`z_r\in[0,1]^N`$, with $`0<\bar z_r<1`$ where the bar is the component average. This excludes the zero seed and the singular phase at exact equilibrium. At exact equilibrium one may extend (20) by the constant solution with zero error. If $`z_r\to z`$, set $`p=\bar z`$, $`u=z-p\mathbf1`$ and $`Y(t)=e^{(P-I)t}u`$. Then
```math
\boxed{\lim_{r\downarrow1} I(r)=
\frac1{\sqrt N}\int_0^\infty\|Y(t)\|_2\,dt+
\left|\frac1{Np}\int_0^\infty Y(t)^\top P Y(t)\,dt\right|.}
```
For $`p=0`$ define the second term to be zero. In particular, even without convergence of $`z_r`$, $`I(r)\to0`$ **if and only if** $`\|z_r-\bar z_r\mathbf1\|_2\to0`$.

**Proof.** Row sums give $`R_0=r`$, principal unit vector $`\mathbf1/\sqrt N`$ and equilibrium $`a\mathbf1`$. Indeed at a positive equilibrium its maximum component $`M`$ satisfies $`M\le r(1-M)M`$ and the minimum $`b`$ satisfies $`b\ge r(1-b)b`$, forcing $`M\le a\le b`$. All components are below one by the equilibrium equations in the physical cube. The same clipping argument as in Part I preserves $`[0,a]^N`$. Equation (20) is $`a q\mathbf1`$ with $`q'=\epsilon q(1-q)`$ and $`q(0)=p_r:=\bar z_r`$, by (19) and the identity for $`\tanh`$.

Put $`X=v/a`$, $`m=\bar X`$, $`y=X-m\mathbf1`$ and $`Q=I-\mathbf1\mathbf1^\top/N`$. With $`\odot`$ denoting componentwise product we have
```math
X'=(P_r-I)X+\epsilon G_r(X),\quad G_r(X)=(\mathbf1-X)\odot(P_rX),
```
```math
y'=(P_r-I)y+\epsilon QG_r(X),\qquad
m'=\epsilon\left[m(1-m)-\frac{y^\top P_r y}{N}\right].
```
In particular $`m'=\epsilon\overline{G_r(X)}\ge0`$, so $`m\ge p_r`$. The normalized error is $`\sqrt{\|y\|_2^2/N+(m-q)^2}`$ by orthogonality.

On $`\mathbf1^\perp`$, $`I-P_r`$ has a uniform positive lower bound $`\gamma I`$ for all sufficiently small $`\epsilon`$. Indeed the limiting quadratic form is $`\frac12\sum_{ij}P_{ij}(y_i-y_j)^2`$, strictly positive on the unit sphere in this subspace by connectivity. Use compactness and matrix convergence. Also $`\|P_r\|_2\le1`$ by Jensen's inequality and column sums. On the cube $`G_r`$ is 2-Lipschitz in Euclidean norm, by expanding the product difference and bounding the two diagonal factors by one. As $`QG_r(m\mathbf1)=0`$, differentiating $`\|y\|_2^2/2`$ gives an upper bound $`-(\gamma-2\epsilon)\|y\|_2^2`$. For $`\epsilon\le\gamma/4`$ this yields
```math
\|y(t)\|_2\le \|Qz_r\|_2 e^{-\gamma t/2}\le Np_r e^{-\gamma t/2}.
```
The last inequality uses nonnegativity. On each fixed compact time interval $`y(t)\to Y(t)`$, since variation of constants in the $`y`$ equation has a forcing term bounded by $`\epsilon\sqrt N`$ and the matrix exponentials converge uniformly there by their power series. Also $`m,q\to p`$ at fixed times since both derivatives are bounded by $`\epsilon`$. The first integral in the formula now follows by dominated convergence.

To handle either sign of the mean error put
```math
h=m-q,\qquad F_r=-\frac{y^\top P_r y}{Nm},\qquad L=\epsilon^{-1}\log(m/q).
```
Then $`L(0)=0`$, $`L'=F_r-h`$ and $`L`$ has the sign of $`h`$. We have $`|F_r|\le Np_r e^{-\gamma t}`$. Thus $`F_r\to F=-Y^\top P Y/(Np)`$ in $`L^1`$ by dominated convergence, also for $`p=0`$ with $`F=0`$ by the bound. On every finite interval $`|L|`$ is absolutely continuous and
```math
(|L|)'\le |F_r|-|h|\quad\text{a.e.}
```
This follows by the sign rule off the zero set and the zero derivative of $`|L|`$ wherever differentiable at a zero. Consequently $`\int_T^\infty |h|\le |L(T)|+\int_T^\infty |F_r|`$ for every $`T\ge0`$. In particular $`h`$ is integrable. For each fixed sufficiently small $`\epsilon>0`$, $`m`$ has a limit by monotonicity, and $`q\to1`$, so integrability forces $`m\to1`$. Hence $`L(\infty)=0`$ and $`\int h=\int F_r`$ on the half-line.

It follows that $`\liminf\int|h|\ge|\int F|`$. For the reverse bound, on $`[0,T]`$ we have $`\int|h|\to0`$ and $`L(T)\to\int_0^T F`$. Apply the tail inequality, take the upper limit as $`r\downarrow1`$, and then let $`T\to\infty`$. This gives $`\limsup\int|h|\le|\int F|`$. As in Part II, replacing the sum of the two nonnegative component magnitudes by their Euclidean combination costs at most their minimum. This tends pointwise to zero and is dominated by $`\sqrt N e^{-\gamma t/2}`$. This proves the formula.

The first term is strictly positive whenever $`u\ne0`$ by continuity at time zero. When $`u=0`$ both terms vanish. Compactness of the seed cube and application of the formula to convergent subsequences prove the equivalence for arbitrary seeds. $`\square`$

For the swap, $`Y=e^{-2t}(1/2,-1/2)^\top`$ and $`P Y=-Y`$, recovering Part II. For $`P=\mathbf1\mathbf1^\top/N`$, $`Y=e^{-t}u`$ and $`PY=0`$. This last special case is already implicit in the explicit solution of Prasse, Devriendt and Van Mieghem ([Chaos 31, 063115](https://doi.org/10.1063/5.0048779), Theorem 4; also in [arXiv:2102.13151](https://arxiv.org/abs/2102.13151)).

## IV. A necessary condition without equal row sums

Under the source assumptions and with (20) defined, let $`Q_\infty`$ project orthogonally off $`v_\infty`$. Then $`I\to0`$ requires $`\|Q_\infty v(0)\|_2/\|v_\infty\|_2\to0`$. Indeed the equilibrium box is invariant by the same face argument, since the infection term on an upper face is bounded by its equilibrium value. Inside the box, $`\|v'\|_2\le(\|S\|_2+\|B\|_2)\|v_\infty\|_2`$. Choose a common positive bound $`C`$ on the matrix norm sum along the convergent sequence. As (20) has zero projection, writing $`b=\|Q_\infty v(0)\|_2/\|v_\infty\|_2`$ gives
```math
E(t)\ge\max(0,b-Ct),\qquad I\ge b^2/(2C).
```
For networks outside the class of Part III this argument gives a necessary condition, not a sufficient one. The exact condition is in [every-network.md](every-network.md), Theorem B.
