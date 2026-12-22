# A sharp real equilibrium bound near every line configuration

## 1. The theorem

Let $p=((c_i,m_i))_{i=1}^n$ consist of pairwise distinct points of the Euclidean plane and positive real masses, with $n\ge2$. Put
```math
V_p(X)=\tfrac12\|X\|^2+\sum_i\frac{m_i}{\|X-c_i\|},\qquad
F_p(X)=\nabla V_p(X)=X-\sum_i\frac{m_i(X-c_i)}{\|X-c_i\|^3}.
```
Count distinct zeros of $F_p$ outside the sites, using positive distances. A simple zero has invertible $D_X F_p$. All neighborhoods below use the usual topology on the product of the labeled site and mass coordinates.

**Theorem.** At any $p_0$ with sites on a line through zero, the number is $n+1$ or $n+3$. There is an open neighborhood of $p_0$ in the full $3n$ real coordinates where the number is between $n+1$ and $n+3$ inclusive. If all zeros at $p_0$ are simple, the number stays constant locally. Otherwise there are $n$ simple zeros and one triple zero at $p_0$. Every neighborhood then realizes each of the three counts $n+1,n+2,n+3$.

For each $n$ the upper bound is attained with only simple zeros on an open set. For $n\ge3$ one can take the entire open set to have noncollinear sites. A site at the origin is allowed throughout. There is no requirement that the sites themselves satisfy any equations.

## 2. The count on the line and off it

For every orthogonal map $R$, replacing all $c_i$ by $Rc_i$ and $X$ by $RX$ transforms the force to $RF_p(X)$. A permutation of the site-mass pairs leaves it unchanged. Both transformations act by homeomorphisms on parameter space. An orthogonal change of coordinates and a relabeling therefore put $c_i=(a_i,0)$ with $`a_1<\cdots<a_n`$. Use $p=p_0$ until otherwise specified. On the axis the second component vanishes and the first equals
```math
f(x)=x-\sum_i m_i\frac{x-a_i}{|x-a_i|^3},
\qquad f'(x)=1+2\sum_i\frac{m_i}{|x-a_i|^3}>0 .
```
At a pole the limits from the left and right are respectively $+\infty$ and $-\infty$ by the single singular term. At the two infinities $f(x)-x\to0$. Thus each of the $n+1$ complementary intervals has exactly one zero. By evenness of $V$ in $y$ the Hessian on this axis is diagonal with entries
```math
f'(x),\qquad T(x)=1-\sum_i\frac{m_i}{|x-a_i|^3}.
```

For independent variables $x,s$ write
```math
L_i(x,s)=s-2a_i x+a_i^2,\qquad
D=\bigcap_i\{L_i>0\},\qquad
G(x,s)=s/2+\sum_i m_i L_i(x,s)^{-1/2}.
```
This domain is open and convex. The Hessian has quadratic form
```math
D^2G[(h,k),(h,k)]=\frac34\sum_i m_i L_i^{-5/2}(k-2a_i h)^2 .
```
For equality to zero both $k=2a_1 h$ and $k=2a_2 h$ must hold, forcing $h=k=0$. Thus $G$ has at most one stationary point, since along any nonconstant segment its directional derivative increases strictly. Differentiating $G$ in $s$ and $x$ gives the stationary equations
```math
\sum_i m_i L_i^{-3/2}=1,\qquad \sum_i a_i m_i L_i^{-3/2}=0.\qquad\text{(1)}
```

The map $(x,y)\mapsto (x,x^2+y^2)$ pulls $G$ back to $V$ and has determinant $2y$. Every off-axis zero therefore comes from a stationary point with $s>x^2$, which gives precisely the pair $(x,\pm\sqrt{s-x^2})$. At each, the Hessian of $V$ is a congruence of the positive definite Hessian of $G$, since the first derivatives of $G$ vanish there. These zeros are simple.

On the axis $2G_s(x,x^2)=T(x)$ and $G_x(x,x^2)+2xG_s(x,x^2)=f(x)$. Thus the degenerate axis zeros correspond exactly to stationary points with $s=x^2$. By uniqueness in $D$, at most one degenerate zero exists, and if it does there is no off-axis pair. This proves the line count and leaves just one possible singularity.

**Criterion.** If the $a_i$ do not include both signs, (1) is impossible by positivity and distinctness. With both signs there is always a unique stationary point in $D$. Indeed the inequalities from one negative and one positive site imply $s\ge c|x|-C$ for constants $c>0,C>0$. On a nonempty sublevel $G\le M$ this and $s\le 2M$ bound $x,s$ and bound $s$ below. Each $m_i/\sqrt{L_i}\le M-s/2$ is then bounded, keeping the sublevel away from the boundary. The sublevel is compact, so $G$ attains a minimum in $D$. The sign of $s-x^2$ at this point distinguishes the pair, the degenerate case and the case with only simple axis zeros.

## 3. One cubic at a singular configuration

Suppose $(b,0)$ is the degenerate zero. Set
```math
d_i=b-a_i\ne0,\qquad w_i=\frac{m_i}{|d_i|^3}>0,\qquad
\mu=\sum_i w_i/d_i,\qquad \nu=\sum_i w_i/d_i^2.
```
By (1), $\sum_i w_i=1$ and $\sum_i a_i w_i=0$. In particular
```math
\nu-\mu^2=\sum_i w_i(1/d_i-\mu)^2>0\qquad\text{(2)}
```
because the nonzero $d_i$ are distinct and there are at least two.

Introduce $u$ as a free real variable near zero. Then
```math
H(x,u)=G(x,x^2+u)=\frac{x^2+u}{2}+\sum_i m_i((x-a_i)^2+u)^{-1/2}
```
is real analytic near $(b,0)$, including small negative $u$. This is a stationary point. The Hessian there, by differentiating or applying the change of coordinates to the quadratic form in §2, is
```math
\begin{pmatrix}A&B\\ B&C\end{pmatrix}
=\frac34\sum_i \frac{m_i}{|d_i|^5}
\begin{pmatrix}4d_i^2&2d_i\\2d_i&1\end{pmatrix}
=\begin{pmatrix}3&3\mu/2\\3\mu/2&3\nu/4\end{pmatrix}.
```
Since $A>0$, the implicit function theorem solves $H_x=0$ uniquely nearby as $x=\xi(u)$ with $\xi(0)=b$. For $K(u)=H(\xi(u),u)$ we have $K'=H_u(\xi(u),u)$, $K'(0)=0$, and
```math
\xi'(0)=-B/A,\qquad K''(0)=C-B^2/A=\tfrac34(\nu-\mu^2)>0.
```
For $u=y^2$, the force components are $H_x$ and $2yH_u$. Thus on the graph $x=\xi(y^2)$ where the first component vanishes, the second component is
```math
h(y,p_0)=2yK'(y^2)=\tfrac32(\nu-\mu^2)y^3+O(y^5).
\qquad\text{(3)}
```
In particular $\partial_y^3 h(0,p_0)=9(\nu-\mu^2)>0$. This is a zero of order exactly three after eliminating one regular equation. Equivalently, in local analytic coordinates $(F_{p_0,1},y)$, quotienting by the first equation leaves one equation equal to $y^3$ times an analytic unit, of local length three.

## 4. Perturbing all coordinates

Write $F_{p,j}$ for component $j$ of $F_p$. It is jointly analytic near each zero and its parameters because all squared distances there are strictly positive. At $(b,0,p_0)$ we have $\partial_x F_{p_0,1}=3$. Apply the implicit function theorem with $(y,p)$ free. In a product of open neighborhoods of $b,0,p_0$, the solutions of $F_{p,1}=0$ are precisely the graph $x=\phi(y,p)$ with $\phi$ analytic. At $p_0$ uniqueness gives $\phi(y,p_0)=\xi(y^2)$ after shrinking. Define
```math
h(y,p)=F_{p,2}(\phi(y,p),y).
```
This agrees with (3) at $p_0$. Continuity gives $\partial_y^3h>0$ on a product $(-\delta,\delta)\times U$ around $(0,p_0)$. Four distinct roots at fixed $p$ would give at least three roots of $h_y$, two of $h_{yy}$ and one of $h_{yyy}$ by Rolle's theorem, impossible. Each root of $h$ gives exactly one solution in this box. There is at least one such root for all nearby parameters since by (3) we can fix two opposite small endpoints inside the interval where $h$ has opposite signs at $p_0$, and these signs persist. No reflection symmetry was assumed at $p\ne p_0$.

Choose disjoint open boxes about the finitely many base zeros, each avoiding sites, with the preceding properties for the singular box if present. In each simple box the implicit function theorem gives precisely one simple zero for all nearby parameters. These choices can be made simultaneously by shrinking the parameter neighborhood. We check that the boxes account for **all** equilibria.

Fix bounds in a neighborhood of $p_0$ so that $`\|c_i\|\le R`$, $`m_i\ge m_*>0`$, $\sum_i m_i\le M$, and $`\|c_i-c_j\|\ge 2\rho>0`$ for $i\ne j$. These follow by continuity and finiteness. For a zero with $`\|X\|>R+1`$, each distance exceeds one and the force equation implies $`\|X\|\le M`$. Hence every zero has norm at most $B_0=\max(R+1,M)$. If $`r_i=\|X-c_i\|<\rho`$, all other distances exceed $\rho$, so isolating the $`i`$th summand gives
```math
\frac{m_*}{r_i^2}\le \frac{m_i}{r_i^2}
\le B_0+\frac{M}{\rho^2}.
```
Consequently every distance at a zero is at least $`\min(\rho,\sqrt{m_*/(B_0+M/\rho^2)})>0`$. If there were extraneous zeros for parameters arbitrarily close to $p_0$, take a sequence of such parameters converging to $p_0$ and a convergent subsequence of the bounded zeros outside the boxes. Its limit avoids all sites by the distance bound, is a zero by continuity, and belongs to the closed complement of the boxes, a contradiction.

Thus the simple count persists in the nonsingular case. Otherwise the $n$ simple boxes and the one box with between one and three zeros prove the claimed bounds. This proves the neighborhood estimate without any preparation theorem.

## 5. Sharpness for every size

Take $a_i=i-(n+1)/2$ for $i=1,\ldots,n$, $w_i=1/n$, and
```math
m_i=w_i(a_i^2+1)^{3/2}.
```
The sites are distinct, the weights sum to one and $\sum_i a_i w_i=0$ by reflection. Thus $(x,s)=(0,1)$ satisfies (1). Section 2 gives $n+3$ simple equilibria at these data, including $(0,\pm1)$. By §4 the count and simplicity persist on an open neighborhood. For $n\ge3$ move just the first site by a sufficiently small nonzero vertical displacement. The second and third sites determine the original line, so the three are noncollinear. Their nonzero signed area persists on an open set inside the same neighborhood. The lower count $n+1$ is also attained on open sets by taking all $a_i>0$ and applying §§2 and 4.

Degeneracy occurs for every $n$ as well. With the same sites and weights choose any $`b\notin\{a_i\}`$, and take $m_i=w_i|b-a_i|^3$. Now $(b,b^2)$ satisfies (1). Conversely every singular case has this form with its own sites, $b$, and positive weights of sum one and weighted site mean zero, by §3.

## 6. All three nearby counts at every triple zero

The bound and sharpness are now complete. For the additional classification we use the classical Weierstrass preparation theorem for analytic functions. We show that two explicit physical variations give independent local coordinates for the coefficients of a depressed cubic.

Keep the notation of §3 and consider the two-parameter family
```math
c_i(t,v)=(a_i,v),\qquad m_i(t,v)=w_i(d_i^2+t)^{3/2},
\qquad p(0,0)=p_0 .
```
All parameters are real and small, allowing either sign of $t$. For $v=0$, the lifted stationary point is precisely $(b,b^2+t)$ by (1). Thus $t>0$ gives the pair $(b,\pm\sqrt t)$ and $`t<0`$ gives only simple axial zeros. This already proves that the upper count is attained on open sets arbitrarily close to every triple configuration.

For $v=0$ repeat the construction of $H,\xi,K$ with the varying masses. Denote the resulting implicit function by $\xi(u,t)$ and write
```math
h(y,p(t,0))=yQ(y^2,t),\qquad Q(u,t)=2\partial_u K(u,t).
```
These are jointly analytic by the same implicit function theorem. Since $\xi(t,t)=b$ by local uniqueness at the lifted stationary point, $Q(t,t)=0$. Put $\gamma=\tfrac32(\nu-\mu^2)>0$. Then $Q_u(0,0)=\gamma$ and $Q_t(0,0)=-\gamma$. Translation of the sites gives the exact identity
```math
h(y,p(t,v))=v+(y-v)Q((y-v)^2,t)
```
because writing $z=y-v$ leaves the first equation unchanged from height $z$ at $v=0$ and adds $v$ to the second component. Consequently the derivatives at $t=v=0$ satisfy
```math
\partial_t h(0,p(t,v))=0,\quad \partial_v h(0,p(t,v))=1,\quad
\partial_t h_y(0,p(t,v))=-\gamma.\qquad\text{(4)}
```

By (3) the real analytic germ $h$ is regular of order three in $y$. Preparation gives
```math
h(y,p)=E(y,p)(y^3+A_2(p)y^2+A_1(p)y+A_0(p))
```
with $E(0,p_0)=\gamma$, each $A_j(p_0)=0$, and $E$ nonvanishing nearby. One can equivalently complexify the convergent power series and use uniqueness under conjugation to obtain real coefficients. At $y=0$ the parameter differentials at $p_0$ are
```math
d h=\gamma\,d A_0,\qquad d h_y=E_y(0,p_0)\,d A_0+\gamma\,d A_1 .
```
By (4), $(d A_0,d A_1)$ has rank two even on this two-parameter family. Setting $Y=y+A_2/3$ gives $Y^3+P Y+S$ where
```math
P=A_1-A_2^2/3,\qquad S=A_0-A_1 A_2/3+2A_2^3/27 .
```
The differentials of $P,S$ are $d A_1,d A_0$ there. Thus these are two local parameter coordinates by the inverse function theorem (on the full space, complete their independent differentials by linear coordinates).

All real roots of the cubic are inside the graph neighborhood after shrinking the parameters. Indeed the roots in $y$ tend uniformly to zero, since for $|y|\ge\epsilon>0$ the sum $\sum_{j=0}^2 |A_j||y|^{j-3}$ is less than one for sufficiently small coefficients. Therefore the total count, including the $n$ simple zeros, is
```math
\begin{cases}
n+3 & -4P^3-27S^2>0,\\
n+2 & -4P^3-27S^2=0,\quad (P,S)\ne(0,0),\\
n+1 & -4P^3-27S^2<0\ \text{or}\ (P,S)=(0,0).
\end{cases}
```
Indeed for $P\ge0$ the cubic is strictly increasing. For $`P<0`$ put $r=\sqrt{-P/3}$, so its local maximum and minimum are $S+2r^3$ and $S-2r^3$. Their signs give the stated alternatives by monotonicity on the three intervals cut out by $-r,r$. All alternatives occur arbitrarily close to the origin in $(P,S)$, in particular the double-root case at $(-3r^2,2r^3)$ with small $r>0$. This finishes the theorem.

## 7. Scope of the formal proof

[Lean and Mathlib](lean/README.md) prove the exact count at every line configuration, the full parameter neighborhood upper bound and sharpness on open sets, including noncollinear ones. Two variants of the arguments above help explain the formal proof.

* For uniqueness in §2, suppose two stationary points have distance squares $L_i,L'_i$ and weights $w_i=m_iL_i^{-3/2}$ and $w'_i=m_i(L'_i)^{-3/2}$. The two equalities in (1) and the affine form of the $L_i$ give $\sum_i(w_i-w'_i)(L'_i-L_i)=0$. Each summand is nonnegative and vanishes only at $L_i=L'_i$. Two distinct sites then determine $x,s$.
* For collision exclusion in §4, let $`T_j=m_j(X-c_j)/\|X-c_j\|^3`$. At every solution, $`\|X-\sum_{j\ne i}T_j\|\,\|X-c_i\|^2=m_i`$. Near a putative collision with site $i$ the left side extends continuously with value zero, since the other sites are distinct. This contradicts positivity. The formal proof combines this local exclusion with a uniform bound at infinity and compactness.

The lower bound throughout the neighborhood, the local analytic length interpretation and the full discriminant classification in §6 are additional paper results.
