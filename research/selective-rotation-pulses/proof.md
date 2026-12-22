# The fastest selective rotations: proofs

> **Status:** written by an AI agent (OpenAI GPT-6.3 Astra, via Codex) and checked step by step by a separate AI referee (Anthropic Claude), whose report is [audit-opus/AUDIT.md](audit-opus/AUDIT.md). No human review. Lean checks the comparisons of §2 and §3 with constant pulses at $`\Delta=1/5`$ only, see [lean/faithfulness.md](lean/faithfulness.md). Theorem 3, on the exact range of failure, has its own page: [region.md](region.md).

**Words.** The *field* $`u`$ is the control. The *resonant* spin has offset 0 and the *detuned* spin has offset $`d=\Delta>0`$. A *constant* is a pulse with one constant field. A *bang* or *saturated* pulse has field $`+1`$ or $`-1`$. A *detuned turn* is one full rotation of the detuned spin about its own, tilted axis. A *gate* or *matrix endpoint* is the pair of rotations required at the end. We scale the field bound $`\omega_0`$ to 1. For general $`\omega_0`$ replace $`\Delta`$ by $`\Delta/\omega_0`$ and multiply times by $`1/\omega_0`$. A *lift* of a rotation is one of the two unit quaternions $`\pm q`$ that represent it.

## Statement and model

Ansel, Glaser and Sugny, [*Selective and Robust Time-Optimal Rotations of Spin Systems*, arXiv:2010.12454v2](https://arxiv.org/pdf/2010.12454v2#page=9), p. 9, Conjecture 1, state

> Time-optimal selective transformations are given by singular trajectories of Pontryagin Hamiltonian.

We use exactly the two rotation matrices in [Eq. (2)](https://arxiv.org/pdf/2010.12454v2#page=4), the real control of §2.1, and the selective range of §3. Proposition 1 identifies a singular arc with a constant field. A mixed trajectory with a bang and a singular arc is a separate class in §2.2. The quotation and equation numbers are from arXiv v2. We have not compared them with the journal text.

Write $`E(v)w=-v\times w`$, so $`E(e_i)=\hat\epsilon_i`$ in Eq. (1). The two dynamics are

```math
\dot U_z=E(u e_x+z e_z)U_z,\quad U_z(0)=I,\qquad z=0,d,
```

with $`d=\Delta>0`$, $`u`$ measurable and $`|u|\le1`$ almost everywhere. The endpoint is $`U_0(T)=\exp(\varphi E(e_x))`$, $`U_d(T)=I`$. Thus the signed area $`A=\int_0^T u`$ must be $`\varphi+2\pi j`$ for an integer $`j`$. No lift of either matrix is prescribed. Set

```math
w=\sqrt{1+d^2},\quad L=2\pi/w,\quad
\tau(r)=\sqrt{4\pi^2-r^2}/d\quad (|r|\le L).
```

The cutoff from (11)–(12) at unit amplitude and $`0<\varphi<2\pi`$ is $`d_0=\sqrt{4\pi^2-\varphi^2}/\varphi`$. Hence $`d<d_0`$ iff $`\varphi<L`$.

**Theorem 1.** Throughout

```math
9/50\le d\le21/100,\qquad 0<\varphi\le\pi/200,
```

the gate is selective. The fastest constant takes $`\tau(\varphi)`$. Four alternating saturated pulses with area $`2\pi+\varphi`$ take strictly less time. The actual minimum is

```math
T_* = L+\tau(\varphi-L),
```

also for the constraint $`A=\varphi`$. A minimizing control uses $`+1`$ for $`L`$, then $`(\varphi-L)/\tau(\varphi-L)`$ for $`\tau(\varphi-L)`$. Thus Conjecture 1 is false at these small angles. At $`\varphi=\pi`$ a constant is still optimal, see [region.md](region.md). The two explicit comparisons below suffice for the refutation independently of the optimality proof.

**Theorem 2.** For any $`d>0`$ and fixed real area $`A`$, with $`U_d(T)=I`$, allow zero time for $`A=0`$. Write $`|A|=mL+r`$ with integer $`m\ge0`$, $`0\le r<L`$. The minimum time is

```math
F(A)=
\begin{cases}
mL & r=0,\\
\min\{mL+\tau(r),\ (m+1)L+\tau(L-r)\}&0<r<L .
\end{cases}
```

For the matrix endpoint take $`\min_{j\in\mathbb Z} F(\varphi+2\pi j)`$. Only $`|\varphi+2\pi j|\le F(\varphi)`$ need be considered. This formula concerns the two endpoints alone, with no additional robustness objective from §4 of the paper. For $`\pi\le|A|\le L`$ and for $`r=0`$ the formula follows from earlier work, see [PRIOR_WORK.md](PRIOR_WORK.md).

## 1. All constant windings

A pulse of duration $`t>0`$ and area $`a`$ has field $`a/t`$. Its detuned angle is $`\sqrt{a^2+d^2t^2}`$. A full detuned turn of area $`r`$ therefore takes $`\tau(r)`$ and is feasible exactly when $`|r|\le L`$. In particular $`\tau(\pm L)=L`$.

Put $`p=\varphi/(2\pi)\in(0,1/400]`$. On the rectangle,

```math
1.016<w<1.022,\quad wp<1,\quad 1-1/w>p.
```

These follow by squaring the bounds on $`w`$ and using $`1-1/1.016>1/400`$. Selectivity follows. For a constant meeting the gate let $`k\ge1`$ count detuned turns. Then

```math
T=\frac{2\pi}{d}\sqrt{k^2-(j+p)^2},\qquad |j+p|\le k/w.
```

If $`|j|\ge k`$ then $`|j+p|\ge k-p>k/w`$. Thus $`|j+p|\le k-1+p`$ and

```math
k^2-(j+p)^2\ge 1-p^2+2(k-1)(1-p).
```

Equality at the smallest possible bound occurs for $`k=1,j=0`$, which is feasible. This proves the constant minimum. It exceeds $`8\pi`$ since $`1-p^2>16d^2`$.

The condition $`p<1-1/w`$ is needed. If $`\varphi<\pi`$ and $`2\pi-\varphi\le L`$, the constant of area $`\varphi-2\pi`$ is feasible and faster than $`\tau(\varphi)`$.

## 2. The four saturated pulses

The architecture of two equal pairs of effective angle $`\pi`$ is already in [Eqs. (30)–(33)](https://arxiv.org/pdf/2010.12454v2#page=12). What differs here is the extra full turn of the resonant spin, which makes the area $`2\pi+\varphi`$. Let

```math
B=2\pi+\varphi,\quad c=-\cos(wB/4)/d^2,\quad
T_4=4(2\pi-\arccos c)/w,\quad
a=(T_4+B)/4,\quad b=(T_4-B)/4.
```

Indeed $`wB/4=\pi/2+x`$ where $`x=\pi(w-1)/2+w\varphi/4>0`$. Using $`w-1=d^2/(w+1)`$ gives

```math
0<x/d^2\le \pi/4+1.022\pi/(800(9/50)^2)<1
```

by $`\pi<22/7`$. Thus $`0<c=\sin x/d^2<1`$. In particular
$`B<6\pi/w<T_4<8\pi/w<8\pi`$, so both durations are positive.

Use $`(+1,a),(-1,b)`$ twice, in that order. The signed area is $`2(a-b)=B`$. In the usual unit quaternion action by conjugation, the lifts for a bang of sign $`s`$ and duration $`t`$ are represented by

```math
q_s(t)=\big(\cos(wt/2),-(s,0,d)\sin(wt/2)/w\big).
```

The minus sign implements Eq. (1), as follows by differentiating the conjugation at zero. The kernel consists of the two real unit quaternions, since commuting with all imaginary vectors forces the imaginary part to vanish. With $`X=wa/2,Y=wb/2`$, the scalar of $`q_-(b)q_+(a)`$ is

```math
\cos X\cos Y-\frac{d^2-1}{w^2}\sin X\sin Y
=\frac{\cos(X-Y)+d^2\cos(X+Y)}{w^2}
=\frac{\cos(wB/4)+d^2c}{w^2}=0.
```

Its square is $`-1`$, which gives the required detuned identity. This proves $`T_4<\tau(\varphi)`$ with no appeal to optimization theory. It also exhibits why the necessity asserted in (34)–(35) fails. The two cosines cancel and neither vanishes.

## 3. Two pieces suffice even without winding

The two pulses in Theorem 1 each give a full detuned turn. Their areas add to $`\varphi`$ and $`|\varphi-L|<L`$. With $`q=\varphi/L=wp<0.003`$,

```math
\frac{\tau(\varphi-L)^2}{L^2}=1+\frac{2q-q^2}{d^2}<1.5^2.
```

Consequently $`T_*<2.5L<3L<T_4`$. The negative field on the second piece has magnitude strictly below one. Both pulses can also be used in reverse order. In [§3.1, Eqs. (37)–(40)](https://arxiv.org/pdf/2010.12454v2#page=12), the mixed comparison uses the same $`\omega_S`$ as the purely singular solution. For a mixed control the constant on the interior arc is free to have another value, here even the opposite sign. Equations (37)–(38) hold with one turn each. Setting the two amplitudes equal is not needed for the endpoint, and it excludes this solution.

## 4. Global lower bound for arbitrary measurable fields

We prove Theorem 2. A prescribed area removes redundant resonant state variables. The state is the running area and $`U=U_d\in SO(3)`$. This reduction is exact since the resonant motion stays in the one-dimensional subgroup of rotations about $`x`$. It also avoids spurious multipliers in the ambient product group. A resonant covector annihilating that subgroup, with zero detuned covector and zero time multiplier, would give an identically zero switching function for every control. Such a vacuous lift cannot identify the constant singular fields of Proposition 1. We use the paper's distinction between a wholly singular control and a concatenation throughout. Assume $`A\ne0`$. The proposed times are feasible by concatenating full turns. Take saturated turns of the sign of $`A`$, then one residual turn of the required signed area if needed. Also $`T\ge |A|`$.

### Existence and a necessary condition

A minimizing sequence has times tending to some $`T\ge |A|>0`$. Rescale each trajectory to $`[0,1]`$. After taking subsequences the fields converge weak-* in the unit ball of $`L^\infty`$ (the predual $`L^1`$ is separable), and the rotations converge uniformly by compactness and uniform Lipschitz bounds. In the integral equation, replacing the rotations by their uniform limit costs an error tending uniformly to zero. The remaining control term converges at each time by weak-* convergence against the limiting entries times interval indicators. The area passes to the limit too. This gives a minimizer.

Here is a derivation of the required maximum principle, including possible abnormal multipliers. On the fixed interval $`[0,T]`$ allow a speed $`1/2\le v\le3/2`$ and signed speed $`|b|\le v`$. The derivatives of time, area and rotation are $`v,b,E(b e_x+vd e_z)U`$. This is a reparametrization by the increasing clock $`\int v`$ with field $`b/v`$. The optimizer is $`(v,b)=(1,u)`$.

Use local coordinates for the final rotation at $`I`$ with differential $`E(h)\mapsto h`$. For every admissible pair take the first variation along its difference $`(\delta v,\delta b)`$ from $`(1,u)`$. In the order area, rotation, time the endpoint derivative is

```math
\left(\int\delta b,\quad
\int U(t)^{-1}(\delta b\,e_x+d\,\delta v\,e_z)\,dt,\quad
\int\delta v\right).
```

Indeed differentiating $`U^{-1}\delta U`$ gives the conjugated variation of the generator, and $`U(T)=I`$. The endpoint map restricted to any finite set of these directions is smooth in their coefficients, including signed coefficients locally, by the convergent iterated-integral series for the linear ODE (degree-$`n`$ time integrals are bounded on compact coefficient sets by $`C^n T^n/n!`$, with polynomial factors in $`n`$ for each fixed derivative order).

The convex cone generated by these vectors and the positive time unit vector is proper. Otherwise a finite collection generates all of $`\mathbb R^5`$ by taking representations of the signed basis vectors. Include the time vector as a separate column. This derivative matrix is onto and has a kernel vector with all entries positive, obtained by representing the negative of each column and summing the resulting zero combinations. Add the last, slack coefficient to the final time coordinate of the smooth map. By the implicit function theorem its level set contains a curve tangent to that positive kernel vector at zero. For small positive parameter all coefficients are positive with sum below one, hence the perturbed controls are admissible by convexity. The positive slack forces a shorter time at identical endpoints, impossible.

There is thus a nonzero supporting covector $`(p_0,M,-\lambda)`$ nonpositive on the cone, with $`\lambda\ge0`$ (a dense convex cone in finite dimensions would contain a simplex surrounding zero and hence the whole space). Set $`(x,y,z)=U(t)M`$. The inequality says $`(1,u)`$ maximizes

```math
(p_0+x)b+(dz-\lambda)v
```

almost everywhere. This follows by testing each vertex of the speed polygon on arbitrary measurable subsets. In particular

```math
f=p_0+x,\qquad u=\mathrm{sign} f\ \text{where }f\ne0\ \text{a.e.},\qquad |f|+dz=\lambda.
```

The last equality uses the interior speed $`v=1`$ and holds everywhere by continuity. The differential equations are

```math
x'=dy,\qquad y'=-dx+uz,\qquad z'=-uy .
```

The vector has constant length and matching endpoints since $`U(T)=I`$. We may therefore work on a time circle, with periodic extension of all variables, and $`f`$ is continuously differentiable. If $`f`$ vanishes identically, $`x=-p_0,y=0,z=\lambda/d`$ and $`uz=dx`$ almost everywhere. Here $`z=0`$ would force all multipliers zero. This proves directly the constant-field property for a wholly singular lift in the reduced problem.

### Simple switchings cannot minimize

At all zeros of $`f`$, $`x=-p_0`$ and $`z=\lambda/d`$. Thus $`|y|`$ has a single value there. If it is positive all zeros are simple and they are finite by compactness and differentiability. Signs alternate. Each positive component starts at the same vector (positive $`y`$), and each negative component starts at the same vector (negative $`y`$). Uniqueness of the constant-field solutions up to the next switching zero therefore gives equal positive durations $`a`$ and equal negative durations $`b`$. Both are strictly below $`L`$. A longer interval would contain a zero after one full turn, and equality would restore the starting vector whereas the exit derivative has opposite sign. Cutting the circle at a positive entry gives $`n\ge1`$ pairs. Cyclic shifts preserve the identity product by conjugation.

Set $`D=w|a-b|/2`$, $`S=w(a+b)/2`$. Then $`0\le D<\pi`$ and $`D<S<2\pi-D`$. The scalar of one pair is

```math
\cos\theta=\frac{\cos D+d^2\cos S}{w^2},\qquad 0\le\theta\le\pi.
```

Since the $`n`$th power is real unit, $`n\theta=k\pi`$ for some integer $`k`$, by taking powers in the plane of the scalar and the imaginary axis of the quaternion. Now $`D<\theta`$ since $`\cos S<\cos D`$. Moreover

```math
\theta^2<\frac{D^2+d^2 S^2}{w^2}.
```

To see this replace $`S`$ by $`S'=\min(S,2\pi-S)\in(D,\pi]`$. The function $`h(t)=\cos\sqrt t`$ is decreasing and strictly convex on $`[0,\pi^2]`$. Its second derivative at $`t=v^2>0`$ is $`(\sin v-v\cos v)/(4v^3)>0`$ there since the numerator starts at zero with derivative $`v\sin v`$. Apply strict Jensen to $`D^2,(S')^2`$ and then use $`S'\le S`$.

Since $`A=n(a-b)`$ and $`T=n(a+b)`$, this yields

```math
w|A|<2k\pi<\sqrt{A^2+d^2T^2}.
```

A constant with area $`A`$ and $`k`$ detuned turns therefore takes time $`\sqrt{(2k\pi)^2-A^2}/d`$ strictly between $`|A|`$ and $`T`$. This contradicts minimality.

### All remaining minimizers decompose into full turns

If $`f`$ has no zeros the control is constant and the conclusion follows from the endpoint. Otherwise $`y=0`$ at every zero. On each component of $`f\ne0`$ the field is saturated and constant, and the vector $`(x,y,z)`$ returns to its initial value at the other end. It cannot lie along the rotation axis, since then $`f`$ would stay zero. Thus the return takes a full period $`L`$, with no earlier return and no longer component since $`f`$ would vanish after $`L`$. Only finitely many components fit. Each has detuned propagator $`I`$.

On the remaining set $`x=-p_0,y=0,z=\lambda/d`$. If it has positive measure, then $`y'=0`$ almost everywhere there (an absolutely continuous function has zero derivative almost everywhere on a level set). Again $`uz=dx`$ and $`z\ne0`$ by nontriviality. Hence a single constant value applies there. Removing the identity pieces, these remaining portions concatenate to one constant with identity endpoint. Its duration is a positive integer number of detuned periods. This argument also covers a circle cut inside one of the components. Splitting constants at full turns proves the decomposition, without assuming finitely many switches in advance.

### Minimizing over turns

For a list of full turns the cost is $`\sum_i\tau(r_i)`$ with $`|r_i|\le L`$, $`\sum_i r_i=A`$. The function $`\tau`$ is strictly concave, since $`\tau''(r)=-4\pi^2/[d(4\pi^2-r^2)^{3/2}]`$. Two interior entries could be varied by opposite amounts in either direction, strictly decreasing cost in at least one direction. Also two opposite saturated turns could be removed. Hence apart from at most one interior entry all turns are saturated with the same sign. If there is any saturated turn this sign must be that of $`A`$, as the interior magnitude is less than $`L`$. When $`r=0`$, the bound $`|A|`$ is attained. Otherwise the number of saturated turns is $`m`$ or $`m+1`$, giving exactly Theorem 2. The winding restriction follows from $`F(A)\ge |A|`$.

## 5. Evaluation on the rectangle

It remains to exclude a faster winding than the two-piece construction. Its time is below $`2.5L`$. Any minimizing decomposition therefore has one or two turns since each costs at least $`L`$. One is excluded by the constant bound. For two, the interior or remaining turn has area $`R=\varphi+2\pi j-sL`$ for $`s=\pm1`$. Necessarily $`|\varphi+2\pi j|\le 2L`$, excluding $`|j|\ge2`$ since $`2-p>2/w`$. For $`j=0`$ only $`s=1`$ is feasible. For $`j=\pm1`$ the area magnitude exceeds $`L`$ by $`1-p>1/w`$, forcing the matching sign and giving $`|R|/L\le w(1+p)-1<0.03`$. This is smaller than $`1-q>0.997`$, so the residual time is strictly greater. This completes Theorem 1.

The formulas determine minimum times and exhibit optimizers. They require no claim that a minimizing control is unique.
