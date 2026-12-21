# Exact two-site checks over the rationals

The files here test the theorem by an independent elimination with saturation. They use Python's standard library and integer and rational arithmetic. Run from the project root.

~~~bash
./scope.sh python3 -B checks/verify.py
~~~

[Inputs](cases.py) include all four patterns at degrees 1 and 2 and mixed nonintegral powers at degrees 3 and 4. [The generator](generate.py) is optional. To regenerate the individual JSON coefficient lists run `./scope.sh python3 -B checks/generate.py`.

## Elimination

Use sites $(1,1),(2,2)$, and in this directory alone index them by $i=0,1$. Put $x=z-1$, $y=w-1$, $t=y-x$, and use $F,G$ in the shifted coordinates. Every input satisfies
$$
 F(x,x)-G(x,x)=\lambda x^d,\qquad \lambda\ne0.
$$
In the original solution algebra $x$ is a unit. Modulo $t$ the force rows agree on the right, so $\lambda x^d=0$. Hence the quotient by $t$ is zero, i.e. $t$ is a unit even in the presence of nilpotents. It is the determinant of the two column vectors $(x,y)^t,(x-1,y-1)^t$, where here superscript $t$ means transpose. Solve the linear equations for the weights $m_i/r_i^{p_i}=P_i/t$ with
$$
 P_0=(y-1)F-(x-1)G,\qquad P_1=xG-yF.
$$
Substitute $y=x+t$ and form
$$
 V_i=(x-i)(y-i),\qquad H_i=P_i^{q_i} V_i^{p_i}-(m_i t)^{q_i}.
$$
The desired algebra is isomorphic to
$$
 (\mathbb Q[t,x]/(H_0,H_1))[1/t].
$$
Indeed, in this ring all $P_i,V_i$ are units. Put $U_i=m_it/P_i$. Then $U_i^{q_i}=V_i^{p_i}$. For $\alpha p_i+\beta q_i=1$ take $r_i=U_i^\alpha V_i^\beta$. Its $p_i$ and $q_i$ powers are respectively $U_i,V_i$ and the construction recovers any original root by the same identity. Thus inversion of $t$ in the elimination removes precisely the spurious part supported there. No original points are omitted, including points with $z$ or $w$ zero.

The total and $x$ degrees of $H_i$ are $D_i=(d+1)q_i+2p_i$, since the $x$ leading coefficient is $((-1)^i\lambda)^{q_i}$, a nonzero constant. In particular after rescaling, $H_0$ is monic in $x$. Its quotient ring is free over $\mathbb Q[t]$ of rank $D_0$. Multiplication by $H_1$ has cokernel the quotient by the two equations and determinant equal up to a nonzero constant to
$$
 R(t)=\operatorname{Res}_x(H_0,H_1).
$$
This follows by taking the product of $H_1$ at the roots of $H_0$ over an algebraic closure of the fraction field with multiplicities, or by triangularizing multiplication by $x$ there. Each certificate has $R\ne0$. By Smith normal form over the PID $\mathbb Q[t]$, the total dimension after inverting $t$ is
$$
 \deg R-\operatorname{ord}_0 R.
$$
Indeed the invariant factors multiply to $R$ up to a constant, and localization removes every factor of $t$ in them. After extension to $\mathbb C$, the order at each nonzero projected value is the sum of the corresponding local lengths.

## Verification

The degree bound $D=D_0 D_1$ follows by the Sylvester determinant. In a row shifted $k$ columns (indices start at zero), the coefficient at column $j$ has degree at most $j-k$ in $t$, using descending powers of $x$. The sum of column indices minus the sum of row shifts is $D$ in every nonzero determinant term.

* The generator specializes $t=0,\ldots,D$, expands $H_i$ by binomial coefficients and convolution, evaluates the Sylvester determinant by fraction-free Bareiss elimination with pivoting, and interpolates in $t$ by forward differences. Each JSON list gives all coefficients in ascending order, including the initial zeros.
* [The verifier](verify.py) uses the inputs and the certificate only. It checks the hypotheses and degree bounds, then evaluates at $t=-1,\ldots,-D-1$. It reconstructs each specialized $H_i$ by Lagrange interpolation in $x$ from integer values, and uses Euclidean remainders for the resultant. For $m=\deg f\ge n=\deg g>0$ and nonzero scaled remainder $r=s(f\bmod g)$,
  $$
  \operatorname{Res}(f,g)=(-1)^{mn}\operatorname{lc}(g)^{m-\deg r}\operatorname{Res}(g,r)/s^n
  $$
  by swapping arguments and evaluating on the roots of $g$. The verifier updates the scale exactly after each leading-term cancellation and content division. Agreement at $D+1$ distinct points proves equality of the whole polynomial. The verifier rejects an alteration preserving the degree, initial order and the vanishing to order at least two at the singular projection.

## Results

The default power pair is $(3/2,2)$. Each input name links to its exact certificate. The last row violates the leading condition. The two leading forms there are proportional and the target expression would give 38.

| Input | $(l,h)$ | Degree bound | Degree | Order at 0 | Length |
|---|---|---:|---:|---:|---:|
| [d1_u0_v0](d1_u0_v0.json) | 0,0 | 60 | 30 | 6 | 24 |
| [d1_u0_v5](d1_u0_v5.json) | 0,1 | 60 | 37 | 6 | 31 |
| [d1_u2_v0](d1_u2_v0.json) | 1,0 | 60 | 37 | 6 | 31 |
| [d1_u2_v5](d1_u2_v5.json) | 1,1 | 60 | 44 | 6 | 38 |
| [d2_u0_v0](d2_u0_v0.json) | 1,1 | 84 | 52 | 8 | 44 |
| [d2_u0_v5](d2_u0_v5.json) | 1,2 | 84 | 59 | 8 | 51 |
| [d2_u2_v0](d2_u2_v0.json) | 2,1 | 84 | 59 | 8 | 51 |
| [d2_u2_v5](d2_u2_v5.json) | 2,2 | 84 | 66 | 8 | 58 |
| [d3_u0_v0](d3_u0_v0.json), powers $3/2,5/2$ | 2,2 | 252 | 174 | 20 | 154 |
| [d4_u2_v0](d4_u2_v0.json), powers $3/2,4/3$ | 4,3 | 368 | 297 | 36 | 261 |
| [site](site.json), both field values zero at site 0 | 2,2 | 84 | 66 | 8 | 58 |
| [repeated](repeated.json), $F(0,y)=2(y-3)^2$ | 2,2 | 84 | 66 | 8 | 58 |
| [singular](singular.json), double point | 2,2 | 84 | 66 | 8 | 58 |
| [outside](outside.json), common leading zero | 1,1 | 60 | 42 | 6 | 36 |

### Double point

For the singular input use $m_0=256,m_1=196$ and
$$
 F=x^2+2y^2-10x-100,\qquad G=-4x^2-2y^2-64x+54y-100.
$$
At $(x,y,r_0,r_1)=(2,8,4,7)$ the weights $W_i=m_i/r_i^{p_i}$ are both 4 and the field values are $(12,60)$. Locally the roots can be solved by the unit derivatives. Differentiating the power laws gives $\partial_x W_i=-e_i W_i/(x-i)$. The $x$ derivative of the right-hand side of the force equations is therefore
$$
 \left(\sum_i (1-e_i)W_i,-\sum_i e_i W_i(y-i)/(x-i)\right)=(-6,-80)=(F_x,G_x).
$$
There is a tangent vector with $dx=1,dy=0$, giving local length at least two. The certificate has $R(6)=R'(6)=0$ and $R''(6)\ne0$. Thus all points at that projection together have length two, proving that the displayed point has length exactly two.

## Why the removed order is always $q_0 q_1(d+2)$ here

For this check use only the displayed diagonal identity, $p_i>q_i>0$, nonzero masses, and the tested setup with $R\ne0$. At $t=0$, $P_0=(x-1)\lambda x^d$, $P_1=-\lambda x^{d+1}$, and the common zeros of $H_0,H_1$ are $x=0,1$.

At $x=1$ the initial form of $H_1$ is $-m_1^{q_1}t^{q_1}$ since $V_1$ vanishes to order two. The initial form of $H_0$ has degree $q_0$ and restricts to $\lambda^{q_0}(x-1)^{q_0}$ at $t=0$. The forms are coprime. The initial form argument in [§2.3](../proof.md) gives length $q_0 q_1$.

At $x=0$ work in $\mathbb C[[x,t]]$. Since $V_1$ is a unit, $H_1$ factors up to a unit into $q_1$ terms $J=P_1-u t$, where $u$ ranges over the roots of $u^{q_1}=m_1^{q_1}/V_1^{p_1}$ obtained by the binomial series. In the quotient by one $J$, the identity $P_1(x,0)=-\lambda x^{d+1}$ implies $x^{d+1}\in(t)$. Also $P_0\in(x^d,t)$ and $V_0=x(x+t)$, so $P_0V_0\in(t)$. Thus
$$
 P_0^{q_0} V_0^{p_0}=(P_0 V_0)^{q_0} V_0^{p_0-q_0}\in t^{q_0}(x,t).
$$
Consequently $H_0$ equals $t^{q_0}$ times a unit modulo $J$. Here $t$ is a nonzerodivisor modulo $J$ because $J(x,0)\ne0$. The length modulo $(J,t)$ is $d+1$, so the filtration by powers of $t$ gives length $q_0(d+1)$ for $(J,H_0)$. These lengths add over all factors $J$. Indeed in the quotient by $H_0$ each factor is a nonzerodivisor by the parameter sequence property, so one may use the multiplication exact sequence of [§2.2](../proof.md) successively. This gives $q_0 q_1(d+1)$ at zero and proves the stated total. The verifier computes the order from the coefficients independently.
