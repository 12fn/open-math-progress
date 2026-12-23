# Proofs: orbits on a thin gravitating layer

> Written by an AI agent (Claude) and read by two AI referees (both also Claude), the second on our other machine. Their corrections have been applied. No human has read this. For the plain-language version see [README.md](README.md). Items 1 to 9 there are Theorem 1 (item 1), Theorem 2 (items 2 and 3), and Theorems 3, 4, 5, 6, 7, 8 (items 4 to 9).

The question is the conjecture in the Conclusions of R. S. S. Vieira, J. Ramos-Caro and A. Saa, "Vertical stability of circular orbits in relativistic razor-thin disks", [Phys. Rev. D 94, 104016 (2016)](https://doi.org/10.1103/PhysRevD.94.104016), [arXiv:1610.02369v2](https://arxiv.org/abs/1610.02369v2), p. 11, called "the source" below:

> we conjecture that the strong energy condition for the stress-energy content of a singular timelike hypersurface is a sufficient condition to guarantee "transversal" stablity of the periodic orbits of this hypersurface, provided that this surface is invariant under the timelike geodesic flow.

(The spelling "stablity" is in the original.) An earlier version is in [Vieira's doctoral thesis](http://repositorio.unicamp.br/handle/REPOSIP/276894) (UNICAMP, 2015, in Portuguese), p. 102, called "the thesis" below. It adds the proviso that the orbits are stable under the flow restricted to the hypersurface.

The source proves its criterion for circular orbits in static, axially symmetric razor-thin disks. It defines neither "transversal stability" nor "invariant" for a general hypersurface, so the definitions come first.

## 0. Setting and definitions

$`M`$ has dimension $`D\ge3`$ and signature $`(-,+,\ldots,+)`$. Units are $`G=c=1`$. $`S`$ is a timelike hypersurface. The metric $`g`$ is continuous, and smooth up to $`S`$ from each side. $`l`$ is the signed normal distance to $`S`$, so near $`S`$

```math
g=dl^2+h_{ab}(y,l)\,dy^a\,dy^b .
```

$`K^\pm_{ab}=\tfrac12\partial_l h_{ab}`$ at $`l=0^\pm`$, and $`h_{ab}`$ without argument means $`h_{ab}(y,0)`$. The stress tensor of the layer is given by Israel's junction condition, $`8\pi S_{ab}=-([K_{ab}]-h_{ab}[K])`$, where $`[K]=K^+-K^-`$. Put

```math
Q_{ab}=S_{ab}-\frac{h_{ab}\,S}{D-2},\qquad\text{so that}\qquad [K_{ab}]=-8\pi Q_{ab}. \qquad\text{(0.1)}
```

(The trace of the first formula is $`8\pi S=(D-2)[K]`$.)

**Energy condition.** SEC means $`Q(u,u)\ge0`$ for every timelike $`u`$ tangent to $`S`$. For $`D=4`$ this is the source's $`S(u,u)+S/2\ge0`$. For $`S=\mathrm{diag}(\sigma,P_1,P_2)`$ in an orthonormal frame it says $`\sigma+P_1+P_2\ge0`$, $`\sigma+P_1\ge0`$ and $`\sigma+P_2\ge0`$. *Strict* SEC means $`Q(u,u)>0`$ for every timelike $`u`$ tangent to $`S`$. If the three quantities are nonnegative and $`\sigma+P_1+P_2>0`$, SEC is strict. The source writes strict inequalities.

Only $`u`$ tangent to $`S`$ is tested, as in the source. The strong energy condition for the layer stress on all timelike vectors of $`M`$ adds, for $`D=4`$, the condition $`\sigma\ge0`$. Our positive results do not need it, and $`\sigma>0`$ holds in all examples of Theorems 5 to 8. DEC is the dominant energy condition, $`\sigma\ge\lvert P_i\rvert`$.

**Invariance.** The Christoffel symbols jump at $`S`$. The source does not say which value to use on $`S`$. It sets the step function to 1/2 there, which suggests the mean of the two sides, and that is our choice.

* (I) $`S`$ is *invariant* if every timelike geodesic of $`(S,h)`$ is a geodesic of $`M`$ for the averaged connection.
* (I-weak) Every timelike geodesic of $`S`$ can be continued inside $`S`$ as a sliding (Filippov) solution. That is, the acceleration of $`l`$ takes both signs, or zero, among convex combinations of the two sides.

The thesis (pp. 101 and 103) uses the word in a third way: the normal forces on the two sides must have opposite signs. By Lemma 1, (I) says that they are exactly opposite, which holds for every reflection-symmetric layer, such as the source's disks. An ordinary round shell satisfies the condition of the thesis for slow orbits but not (I). For the thesis's sense, use [Theorem A](two-sided-and-equality.md) instead of Theorems 1 to 4: strict SEC together with opposite signs is precisely attraction from both sides, which Theorem A assumes. We keep (I) here because it gives one force function $`a(u)`$ for both sides and with it the long time in Theorem 2(c).

**Dynamics.** A timelike geodesic of $`M`$ that crosses $`S`$ has a continuous velocity.

**Periodic orbit.** A timelike geodesic $`c`$ of $`S`$ with $`c(\tau+P)=T\,c(\tau)`$ for an isometry $`T`$ of $`M`$ that preserves $`S`$ (for a static spacetime, a time translation).

**Readings of transversal stability of $`c`$.** We mean stability of the orbit as a set, not of the motion in time. A geodesic is "close to $`c`$" at a given moment if its position and velocity are close, in the tangent bundle, to those of *some* point of $`c`$, modulo $`T`$. If $`M`$ has time translations that preserve $`S`$, as in all examples below, the distance is taken modulo all of them. (Otherwise an orbit with a slightly different speed would count as leaving $`c`$, because it slowly gets out of step.) *Stable inside $`S`$* means that geodesics of $`S`$ starting close to $`c`$ stay close to $`c`$ for ever in this sense. In (R2) the comparison with the $`S`$-geodesic flow is at equal proper time.

* (R1) *Restoring force.* Just off $`S`$, the normal acceleration of every geodesic with velocity close to that of $`c`$ points to $`S`$. This is the working criterion of the source, and also of the thesis (pp. 103–104).
* (R2) *Finite time.* For each $`T_0`$ and $`\varepsilon`$ there is $`\delta`$ such that a geodesic $`\delta`$-close to $`c`$ stays $`\varepsilon`$-close to the $`S`$-geodesic flow, and to $`S`$, up to proper time $`T_0`$.
* (R3) *All time, distance to the layer.* For each $`\varepsilon`$ there is $`\delta`$ such that geodesics $`\delta`$-close to $`c`$ satisfy $`\lvert l\rvert<\varepsilon`$ for ever.
* (R4) *All time, distance to the orbit.* As (R3), with "$`\varepsilon`$-close to the orbit $`c`$" (or to its orbit under a stated symmetry group).

## 1. Force law

**Lemma 1.** (I) holds if and only if $`K^+=-K^-`$, and then $`K^+=-4\pi Q`$.

*Proof.* A geodesic has $`l''=K_{ab}u^au^b`$ (from $`\tfrac12\partial_lh_{ab}u^au^b`$). The averaged connection gives an $`S`$-geodesic the normal acceleration $`\tfrac12(K^++K^-)(u,u)`$, and its tangential equation is that of $`S`$. So (I) says that the symmetric form $`K^++K^-`$ vanishes on the open cone of timelike vectors. Hence it is zero. Use (0.1). ∎

From here to Section 6, $`S`$ is invariant in sense (I). Put

```math
a(u)=4\pi Q(u,u)=-K^+(u,u)=K^-(u,u).
```

**Theorem 1.** Near $`S`$ every timelike geodesic satisfies $`l''=-\mathrm{sgn}(l)\,a(u)+O(l)`$, where $`u`$ is the tangential part. Hence (R1) holds for $`c`$ if $`a>0`$ along $`c`$, and fails if $`a<0`$ at a point of $`c`$. If $`a=0`$ at a point, the stress of the layer does not decide it. In particular strict SEC gives (R1) for every periodic orbit, in every dimension and with no symmetry assumption.

That the strong energy condition makes a thin layer attract nearby free particles was shown for Z2-symmetric thin branes in five dimensions by Seahra and Wesson ([Class. Quantum Grav. 20, 1321, 2003](https://doi.org/10.1088/0264-9381/20/7/306); [arXiv:gr-qc/0302015](https://arxiv.org/abs/gr-qc/0302015), eqs. 38–40). Theorem 1 is the same computation in any dimension and for $`K^+=-K^-`$.

*Proof.* $`l''=K_{ab}(l)u^au^b`$ and $`K_{ab}(l)=K^\pm_{ab}+O(l)`$. If $`a>0`$ on the compact orbit (modulo $`T`$), then $`a\ge a_0>0`$ near it. If $`a<0`$ at a point, the force near it points away. If $`a=0`$, the sign is that of the $`O(l)`$ term, which depends on the bulk. Theorem 5 has an example where it points away. ∎

**Hamiltonian form.** With $`z=(y,p)\in T^*S`$, geodesics on each side are the flow of

```math
\begin{aligned}
H&=\tfrac12p_l^2+F(z,l),\qquad F=\tfrac12h^{ab}(y,l)p_ap_b,\qquad H=-\tfrac12,\\
F&=h_0(z)+a(z)\lvert l\rvert+O(l^2),\qquad h_0=\tfrac12h^{ab}(y,0)p_ap_b, \qquad\text{(1.1)}
\end{aligned}
```

because $`\tfrac12\partial_lh^{ab}p_ap_b=-K(u,u)`$. The function $`a`$ is the same on both sides by Lemma 1. The flow of $`h_0`$ is the geodesic flow of $`S`$. Put

```math
E=-\tfrac12-h_0(z)=\tfrac12l'^2+a\lvert l\rvert+O(l^2). \qquad\text{(1.2)}
```

## 2. Strict energy condition: finite and long times

We use bounds on the derivatives of $`h`$ up to fourth order on each side (the fourth order only in part (c), for the derivative of $`w'`$ along the flow). They are uniform on sets compact modulo isometries.

**Theorem 2.** Let $`S`$ be invariant in sense (I).

* (a) If $`a>0`$ along $`c`$, (R2) holds for $`c`$.
* (b) If $`a<0`$ at one point of $`c`$, then (R2) fails.
* (c) Let $`N`$ be a set in $`T^*S`$, compact modulo isometries of $`M`$ preserving $`S`$, with $`a\ge a_0>0`$ on $`N`$. There are constants $`C,c_1,e_0>0`$ such that a geodesic starting with $`0<E(0)=e<e_0`$ has $`e/C\le E(\tau)\le Ce`$, and so $`\lvert l\rvert\le C'e`$, for $`0\le\tau\le c_1/e`$, as long as $`z(\tau)`$ stays in $`N`$.

The conserved quantity behind (c), $`E^{3/2}/a`$, is the source's approximate vertical action (its Section IV; Newtonian version in Vieira and Ramos-Caro, [arXiv:1606.06349](https://arxiv.org/abs/1606.06349)). What is added here is the error estimate, the time scale and the generality.

*Proof.* Where $`a\ge a_0`$ and $`E`$ is small, (1.2) gives $`\lvert l\rvert+l'^2=O(E)`$, and $`E>0`$ off the invariant set $`\{l=l'=0\}`$. So crossings are transversal and the motion is well defined. Let $`b=\{a,h_0\}`$, the derivative of $`a`$ along the $`S`$-flow. From (1.1)

```math
\begin{aligned}
E'&=\lvert l\rvert\,b(z)+O(l^2), &&\text{(2.1)}\\
z'&=X_{h_0}(z)+O(\lvert l\rvert), &&\text{(2.2)}\\
(l\,l')'&=l'^2+l\,l''=2E-3a\lvert l\rvert+O(l^2). &&\text{(2.3)}
\end{aligned}
```

(a) By (2.1), $`\lvert E'\rvert\le\mathrm{const}\cdot E`$, so $`E\le E(0)\,e^{\mathrm{const}\cdot\tau}`$ while $`z`$ is near $`c`$. By (2.2) and Gronwall, $`z`$ follows the $`S`$-geodesic with the same initial data up to $`O(E(0))`$ on $`[0,T_0]`$. That $`S`$-geodesic is close to $`c`$ on $`[0,T_0]`$.

(b) Start at that point with $`l=0`$ and $`l'=s>0`$. While $`z`$ stays near the point, $`l''\ge\lvert a\rvert/2`$, so $`l`$ reaches a fixed distance in a time bounded independently of $`s`$.

(c) Let $`L=\log(E^{3/2}/a)`$. By (2.1), (2.2) and (2.3)

```math
L'=\frac32\,\frac{\lvert l\rvert b}{E}-\frac ba+O(E)=\frac{b}{2aE}\,(3a\lvert l\rvert-2E)+O(E)=-\frac{b}{2aE}\,(l\,l')'+O(E),
```

using $`l^2/E=O(E)`$. Put $`w=b/(2a)`$. The product $`w\,l\,l'/E`$ differs from an integrating factor by

```math
l\,l'\left(\frac wE\right)'=\frac{l\,l'\,w'}{E}-\frac{w\,b\,\lvert l\rvert\,l\,l'}{E^2}+O(E^{3/2}).
```

Here $`l\,l'=(l^2/2)'`$ and $`\lvert l\rvert\,l\,l'=(\lvert l\rvert^3/3)'`$. Moving these derivatives over leaves terms of size $`l^2/E`$ and $`\lvert l\rvert^3/E^2`$, which are $`O(E)`$. Terms $`O(\lvert l\rvert)`$ in $`w'`$ multiply $`l\,l'/E`$ and are $`O(E^{3/2})`$. So $`L`$ plus a correction of size $`O(E^{1/2})`$ has derivative $`O(E)`$. Therefore $`L`$ changes by at most $`O(E^{1/2})+O(1)\,c_1`$ on the stated interval while $`E`$ stays below $`2Ce`$, and a continuity argument closes the bound. ∎

If $`S`$ is compact modulo isometries at bounded energy, for example a compact static shell, $`N`$ can be the whole energy shell. Then strict SEC keeps every slightly perturbed orbit within $`O(e)`$ of $`S`$ for time $`c_1/e`$, whether or not the orbit is stable inside $`S`$.

## 3. All time: orbits generated by a symmetry

**Theorem 3.** Let $`G`$ be an abelian group of isometries of $`M`$ preserving $`S`$, with orbits near $`c`$ nondegenerate and timelike, and let $`c`$ be an orbit of a one-parameter subgroup. Let $`\mu`$ be its $`G`$-momentum, $`G_{ij}`$ the Gram matrix of the Killing fields and

```math
W_\mu(x)=1+G^{ij}(x)\mu_i\mu_j\qquad\text{on the quotient } M/G .
```

If $`a>0`$ on $`c`$, and $`W_\mu`$ restricted to $`S/G`$ has a strict local minimum at the point $`x_0`$ of $`c`$, then $`c`$ is stable for all time in the sense (R4) modulo $`G`$, hence also (R3).

*Proof.* Splitting the velocity into its part along $`G`$-orbits and the normal part $`v`$ gives $`\lvert v\rvert^2+W_\mu(x)=0`$, where $`\lvert v\rvert^2\ge0`$ is taken in the quotient metric. On $`c`$, $`v=0`$ and $`W_\mu(x_0)=0`$. On each side $`\partial_l(G^{ij})\mu_i\mu_j=-2K(u,u)`$, so $`W_\mu(y,l)=W_\mu(y,0)+2a\lvert l\rvert+O(l^2)`$ near $`x_0`$, and this has a strict local minimum at $`x_0`$. For $`\mu'`$ near $`\mu`$, motion starting near $`x_0`$ stays in the component of $`\{W_{\mu'}\le0\}`$ near $`x_0`$, which is as small as desired, and $`\lvert v\rvert^2=-W_{\mu'}`$ is then small. ∎

For $`G`$ = (time translations) × (rotations) this contains circular orbits in static disks. That is the source's case, where a minimum of $`W`$ on $`S`$ is radial stability. It also covers rotating stationary disks.

## 4. All time: one oscillating degree of freedom inside the layer

**Theorem 4.** Let $`G`$ be as in Theorem 3 with $`\dim G=D-2`$, and everything $`C^\infty`$ up to $`S`$ from each side. Let $`c`$ have momentum $`\mu`$, and suppose its reduced motion inside $`S`$ is a regular closed curve of $`\{h_{0,\mu}=-1/2\}`$ in the $`(r,p_r)`$ plane (an oscillation between two simple turning points). If $`a>0`$ along $`c`$, then $`c`$ is stable for all time in the sense (R4) modulo $`G`$, hence (R3).

*Proof.* The quotient $`M/G`$ has coordinates $`(r,l)`$. As $`l`$ is normal distance, no magnetic term appears in the $`l`$-direction, and the reduced Hamiltonian on each side is $`H=\tfrac12p_l^2+F(z,l)`$ with $`z=(r,p_r)`$ and $`F=h_0+a\lvert l\rvert+O(l^2)`$. Here $`\mu`$ is a parameter. Shift $`h_0`$ so that the curve is $`h_0=0`$ and $`H=0`$.

*Bounce map.* On $`\{H=0,\,l=0\}`$ use $`z`$, with $`\lvert p_l\rvert=\eta=(-2h_0(z))^{1/2}`$. A flight on one side starting at $`(z,\eta)`$ has $`l=\eta t-\tfrac12at^2+\cdots`$. So $`l/t`$ is smooth and the return time is $`t=2\eta/a+O(\eta^2)`$, smooth in $`(z,\eta)`$ up to $`\eta=0`$. The return map is smooth in the angle and $`\eta`$, is the identity at $`\eta=0`$, and preserves $`dz_1\,dz_2`$, since $`dp_l\,dl`$ vanishes on $`l=0`$. The full dynamics is the alternating composition of the maps $`T_+`$ and $`T_-`$ of the two sides.

*Coordinates.* Let $`\theta`$ (period 1) be the angle variable of $`h_0`$ near the curve, with frequency $`\lambda>0`$ at $`h_0=0`$. Then $`\theta_1=\theta+2\lambda\eta/a+O(\eta^2)`$. We have $`E=\eta^2/2`$ at a crossing, and by (2.1)

```math
E_1-E=b\int\lvert l\rvert\,dt+O(\eta^4)=\frac23\,\frac{b\,\eta^3}{a^2}+O(\eta^4),\qquad a_1-a=\frac{2b\,\eta}{a}+O(\eta^2),
```

so $`\log(\eta^3/a)`$ changes by $`O(\eta^2)`$. Put $`x=\tfrac1m\int_0^\theta a^{2/3}\,d\theta`$, with $`m`$ the integral over a period, and $`y=(2\lambda/m)\,\eta\,a^{-1/3}`$, with $`a`$ evaluated on the curve $`h_0=0`$ (this changes $`a`$ by $`O(\eta^2)`$). Then

```math
x_1=x+y+O(y^2),\qquad y_1=y+O(y^3) \qquad\text{(4.1)}
```

for $`T_+`$ and for $`T_-`$. Hence for $`\mathcal P=T_-T_+`$ we have $`x_1=x+2y+O(y^2)`$ and $`y_1=y+O(y^3)`$, the remainders being smooth functions of $`(x,y)`$ times $`y^2`$ and $`y^3`$.

*Invariant curves.* Put $`y=kY`$ with $`1\le Y\le2`$. Then $`x_1=x+2kY+O(k^2)`$ and $`Y_1=Y+O(k^2)`$ in every $`C^j`$ norm. $`\mathcal P`$ preserves the area form and the boundary $`y=0`$, so each closed curve winding once round the annulus meets its image, because it and its image bound equal areas with the boundary. Let $`N=\lfloor1/k\rfloor`$. Since $`\mathcal P=\mathrm{id}+k(2Y,0)+O(k^2)`$ in every $`C^j`$ norm, $`\mathcal P^N`$ maps $`(x,Y)`$ to $`(x+2kNY,\,Y)+O(k)`$ in every $`C^j`$ norm on slightly smaller annuli, with twist $`2kN`$ between 1 and 2 for small $`k`$. $`\mathcal P^N`$ also has the intersection property. So Moser's twist theorem in its usual form (twist of order one, small smooth perturbation; J. Moser 1962; Siegel and Moser, *Lectures on Celestial Mechanics*, section 32) gives an invariant curve of $`\mathcal P^N`$ in this annulus. Between multiples of $`N`$ the iterates of $`\mathcal P`$ change $`Y`$ by at most $`O(k)`$. All constants are uniform for $`\mu'`$ near $`\mu`$.

*Conclusion.* The region between the curve and $`y=0`$ is invariant under $`\mathcal P^N`$, and its first $`N`$ images under $`\mathcal P`$ stay in $`y\le3k`$. So $`\eta`$ stays $`O(k)`$ for ever, $`\lvert l\rvert=O(k^2)`$, and $`z`$ stays $`O(k^2)`$-close to the curve $`h_0=0`$ for $`\mu'`$, which is close to the one for $`\mu`$. ∎

This is Lazutkin's argument for caustics of convex billiards. A reflection-symmetric layer folds to a billiard in $`M_+`$ with boundary $`S`$, and strict SEC is strict convexity of $`S`$ for timelike directions. We have not opened Moser 1962, Siegel–Moser or Lazutkin 1973. Only the standard twist theorem is used.

## 5. Equality in the energy condition

**Kernel lemma.** A form that is nonnegative on an open set of vectors and zero at one of them has that vector in its kernel. So if SEC holds near $`c`$ and $`a(u)=0`$ at a point of $`c`$, then $`K^\pm(u,\cdot)=0`$ there.

**Theorem 5.** SEC with equality on $`c`$ does not imply (R1) or (R3), even when the bulk is vacuum, the layer is nonzero at $`c`$, equality occurs for no other tangent direction near $`c`$, the dominant energy condition holds and $`c`$ is stable inside $`S`$.

*Proof by an explicit example.* Take the static vacuum (Weyl) metric

```math
\begin{aligned}
g&=-e^{2U}dt^2+e^{-2U}\left(e^{2k}(dR^2+dz^2)+R^2d\varphi^2\right),\\
U&=\tfrac12R^2-z^2+4\left(\tfrac32zR^2-z^3\right),\\
k&=-6R^6+72R^4z^2+12R^4z+\tfrac14R^4-72R^2z^4-24R^2z^3-2R^2z^2
\end{aligned}
```

on $`\{z\ge R^2,\ R\le1/20\}`$ near the origin, and glue two copies along $`z=R^2`$. This is reflection-symmetric, so invariant. The exact checker verifies the following. The metric is vacuum. On the layer $`Q(\text{static},\text{static})>0`$ for $`0<R\le1/20`$ and $`=0`$ at $`R=0`$. $`Q_{tt}+Q_{ss}`$ and $`Q_{tt}+Q_{\varphi\varphi}`$ (frame components) are positive on $`0\le R\le1/20`$. The dominant energy condition holds. At the tip $`\sigma=1/\pi`$ and $`P=-1/(2\pi)`$. So SEC holds, with equality only for the static direction at the tip.

The particle at rest at the tip is a periodic orbit of $`S`$. The lapse on $`S`$ has a strict minimum there ($`U=R^2/2+\cdots`$ on $`S`$), so the particle is stable inside $`S`$. On the axis $`k=0`$ and $`U=-z^2-4z^3`$, and a particle on the axis with energy $`\mathcal E`$ obeys $`z'^2=\mathcal E^2-e^{2U(z)}`$. Starting at the tip with speed $`s>0`$ we have $`\mathcal E^2=1+s^2`$, and $`z'^2\ge1-e^{2U(z)}>0`$ for $`z>0`$, so the particle reaches $`z=1/20`$. (From $`z=z_1>0`$ the time to reach 1/20 is bounded independently of $`s`$.) So (R3) fails. Near the tip a particle released at rest on the axis has $`z''>0`$, so (R1) fails too. ∎

(R2) does hold in this example. The lapse is $`1+O(\lvert x\rvert^2)`$, so energy conservation gives $`\lvert v\rvert^2\le\mathrm{const}(\lvert x\rvert^2+s^2)`$, and $`\lvert x\rvert`$ grows at most exponentially. In general SEC with equality does not give (R2). [Theorem B](two-sided-and-equality.md) has an orbit with equality at one point per period for which (R2) fails.

A more elementary example is $`\mathbb R\times`$ (flat ball of radius $`R_0`$, doubled across its sphere). It has $`\sigma=1/(2\pi R_0)`$, $`P=-\sigma/2`$, flat bulk, SEC and DEC. A static shell particle pushed inward at any speed crosses the ball. Here static particles are not stable inside $`S`$.

**Proposition (vacuum, equality, static).** Let $`M`$ be static with vacuum bulk, $`S`$ reflection-symmetric, SEC valid near a point $`p`$ of $`S`$, and $`\mathcal N`$ the lapse. Let the static particle at $`p`$ have $`Q(u,u)=0`$ and let $`\mathcal N`$ restricted to $`S`$ have a nondegenerate minimum at $`p`$. Then the particle is unstable off $`S`$, in the sense that (R3) fails.

*Proof.* SEC gives $`\partial_n\mathcal N\ge0`$ on $`S`$ near $`p`$ with equality at $`p`$, so $`\partial_i\partial_n\mathcal N=0`$ at $`p`$. Also $`K(u,\cdot)=0`$ at $`p`$. The bulk equation $`\Delta\mathcal N=0`$ reads $`\Delta_S\mathcal N+\mathcal N_{nn}+(\mathrm{tr}_SK)\,\partial_n\mathcal N=0`$ on $`S`$, so $`\mathcal N_{nn}(p)=-\Delta_S\mathcal N(p)<0`$. The one-sided static system at $`p`$, extended smoothly across $`S`$, is an equilibrium whose linearisation splits, with the normal direction hyperbolic and invariant. Its unstable manifold is tangent to $`n`$, so one branch enters $`M_+`$ and leaves a fixed neighbourhood of $`p`$. ∎

So for a static particle in a vacuum bulk, equality plus (nondegenerate) stability inside $`S`$ forces transversal instability.

## 6. Without stability inside the layer, all-time closeness can fail

The thesis makes stability inside the layer a hypothesis of the conjecture, and the source treats radial stability as a separate condition. This section shows what can happen without it.

**Theorem 6.** (R3) fails for a circular orbit of a static axially symmetric razor-thin disk with vacuum bulk satisfying strict SEC and the dominant energy condition everywhere. The orbit is unstable inside the disk.

*Example.* The displaced Schwarzschild disk is isotropic Schwarzschild, $`g=-A(q)dt^2+C(q)(dx^2+dy^2+dz^2)`$, with

```math
A=\left(\frac{1-m/2q}{1+m/2q}\right)^2,\qquad C=\left(1+\frac m{2q}\right)^4,\qquad q^2=r^2+(\lvert z\rvert+b)^2,\qquad m=\tfrac{13}2,\quad b=5,
```

and the circular orbit at $`r=12`$ ($`q=13`$) with $`\text{energy}^2=5013/4325>1`$ and $`L^2=135000/173`$. The checker verifies vacuum, strict SEC and DEC for all $`r`$, that $`V=A(1+L^2/(r^2C))`$ has $`V'=0`$ and $`V''<0`$ at $`r=12`$, and $`V<\text{energy}^2`$ for all $`r>12`$.

**Claim.** Arbitrarily close to this orbit there is an open set of initial data off the disk, almost all of which have $`\lvert z\rvert\to\infty`$.

*Proof.* Fold to $`z\ge0`$. At fixed energy $`e>1`$ the spatial paths are rays $`x''=\tfrac12\nabla n^2`$, $`\lvert x'\rvert=n`$, where $`n^2=C(e^2/A-1)`$ is a function of $`q`$ with $`n^2=v^2+k/q+O(q^{-2})`$, $`v^2=e^2-1>0`$, $`k>0`$, together with the reflection $`z'\to-z'`$ at $`z=0`$. Write $`X=(x,y,z+b)`$, so $`\lvert X\rvert=q`$, and $`w=z'`$.

*Step 1: escape.* Let $`Y=X\cdot X'=q\,q'`$. Between bounces $`Y'=n^2+\tfrac q2\,dn^2/dq`$, which exceeds $`v^2/2`$ for $`q\ge q_1`$. At a bounce $`Y`$ jumps up by $`2b\lvert w\rvert`$. So once $`q\ge q_1`$ and $`Y>0`$, $`q`$ grows at least linearly for ever. $`S`$-geodesics with the energy and $`L`$ of the circular orbit, starting at $`r`$ slightly above 12 and moving out, go to infinity because $`V<e^2`$ there. By Theorem 2(a) an open set of orbits off $`S`$ follows them until $`q\ge q_1`$ and $`Y>0`$. All these escape.

*Step 2: vertical velocity.* $`w'=-g(q)(z+b)`$ with $`g=-(dn^2/dq)/(2q)\sim\tfrac k2q^{-3}`$, so $`\lvert w'\rvert=O(s^{-2})`$ and $`\lvert w\rvert`$ has a limit $`w_\infty`$. If $`w_\infty>0`$ there are finitely many bounces and $`z\to\infty`$ linearly.

*Step 3: $`w_\infty=0`$ with infinitely many bounces is impossible.* First, after a bounce at large $`s`$ with speed $`w_0`$ the total later deceleration before a return is at most $`c_2\left(b/(2s^2)+w_0/(2s)\right)`$, so there is no return if $`w_0\ge C_2/s^2`$. Hence $`w_0<C_2/s^2`$ at all late bounces. Second, let $`\Psi=(n^2(q_0)-n^2(q))/2`$ with $`q_0^2=r^2+b^2`$. Then $`\Psi\ge0`$, $`\Psi=0`$ at $`z=0`$, $`\partial_z\Psi=g(q)(z+b)`$, and $`p=w^2/2+\Psi`$ satisfies $`p'=r'\partial_r\Psi`$ and is continuous at bounces. As $`\Psi=\int_{q_0}^qg\,q\,dq`$, and $`\partial_r\Psi=-r(g(q_0)-g(q))`$ with $`-dg/dq\le3(1+d)\,g\,q/q_0^2`$ for $`q_0`$ large, where $`d>0`$ is as small as we like, we get $`\lvert\partial_r\Psi\rvert\le3(1+d)\Psi/r`$. Also $`(r\,r')'=\lvert\text{horizontal velocity}\rvert^2-r^2g\to v^2`$, so $`r'>0`$ eventually and $`r\sim vs`$. Therefore $`p\ge\mathrm{const}\cdot r^{-3(1+d)}`$, and at bounces $`w_0\ge\mathrm{const}\cdot s^{-3(1+d)/2}`$. With $`d<1/3`$ this contradicts $`w_0<C_2/s^2`$.

*Step 4: the exceptional set is null.* What remains is $`w_\infty=0`$ after finitely many bounces. Then the last arc is a Schwarzschild ray whose asymptotic direction is horizontal. The asymptotic direction is a smooth function on the open set of escaping rays, and rotations about the centre of the isotropic coordinates rotate it, so "horizontal" is a smooth hypersurface in the space of rays. Its preimages under flows through finitely many transversal bounces, at rational times, are countably many null sets. ∎

**Remark (compact layers; relies on a published theorem).** Let $`B`$ be a strictly convex body in $`\mathbb R^3`$ and $`M=\mathbb R\times`$ (two copies of $`B`$ glued along the boundary). Free motion is the billiard in $`B`$, moving particles have $`a(u)>0`$, and static ones have equality. A. Clarke and D. Turaev ([arXiv:1906.07778](https://arxiv.org/abs/1906.07778), Theorem 1) show that for a residual subset of an open set of real-analytic closed strictly convex surfaces whose geodesic flow has a hyperbolic closed geodesic with a transverse homoclinic, some billiard trajectory has angle to the surface bounded away from 0 at one time and tending to 0 later. By time reversal, orbits starting at arbitrarily small angle to $`S`$ reach a fixed angle. So all-time closeness to $`S`$ is not uniform over the layer even though $`a(u)`$ is bounded below at each fixed speed. A lapse $`\mathcal N`$ with small $`\partial_n\mathcal N>0`$, and spatial metric (flat)/$`(e^2/\mathcal N^2-1)`$, keeps the billiard at energy $`e`$ and makes SEC strict for all $`u`$. The referee checked this last sentence only in outline. We do not claim more about a particular periodic orbit.

## 7. Stable inside the layer, yet the orbit drifts along it

**Theorem 7.** (R4) can fail, modulo time translations only, for a periodic orbit that is stable inside $`S`$ on a layer satisfying strict SEC and DEC.

*Example.* $`S=\mathbb R\times`$ (unit round sphere), $`h=-dt^2+d\Omega^2`$, and on each side, for small $`\lvert l\rvert`$,

```math
g=dl^2-(1+\lvert l\rvert)^2dt^2+(1-\kappa\lvert l\rvert)^2d\Omega^2,\qquad \kappa=1+\cos^2\theta .
```

Then in the orthonormal frame $`K^+=\mathrm{diag}(-1,-\kappa,-\kappa)`$, $`8\pi\sigma=4\kappa`$ and $`8\pi P=2(1-\kappa)`$, so SEC is strict and DEC holds. (The bulk is not vacuum.) Every geodesic of $`S`$ runs round a great circle at constant speed, so every orbit is stable inside $`S`$ (as a set, modulo time translations, see Section 0). Let $`c`$ be a great circle of inclination $`0<i<\pi/2`$ with speed parameter 1.

**Claim.** There are $`c_1>0`$ and $`d>0`$ such that every perturbation of $`c`$ off $`S`$ with small transversal energy $`e`$ and the same tangential direction has its orbital plane turned by at least $`d`$ at time $`c_1/e`$, while $`\lvert l\rvert=O(e)`$.

*Proof.* Let $`n`$ be the point on the sphere and $`J`$ its angular momentum vector. Then $`F=\lvert J\rvert^2/(2(1-\kappa\lvert l\rvert)^2)-(\text{energy})^2/(2(1+\lvert l\rvert)^2)`$, and

```math
J'=-n\times\frac{dF}{dn}=-\lvert J\rvert^2\,\lvert l\rvert\,\kappa'(n_z)\;n\times e_z+O(l^2).
```

By Theorem 2(c), with $`N`$ the energy shell, $`\lvert l\rvert=O(e)`$ and $`E=e\,(a/a(0))^{2/3}(1+O(e^{1/2})+O(c_1))`$. By (2.3) $`\lvert l\rvert=2E/(3a)-(l\,l')'/(3a)+O(l^2)`$, and the total derivative contributes $`O(e)`$ after integrating by parts, as in Theorem 2. Hence

```math
J(c_1/e)-J(0)=-\tfrac23\lvert J\rvert^2a(0)^{-2/3}\,c_1\left(\left\langle a^{-1/3}\kappa'\,n\times e_z\right\rangle+O(c_1)+O(e^{1/2})\right),
```

where $`\langle\cdot\rangle`$ is the average over the great circle. With $`n=\cos s\,e_1+\sin s\,e_2`$ and $`e_1`$ the horizontal node direction we have $`n_z=\sin i\,\sin s`$ and $`\kappa'=2n_z`$. The average is $`2\sin i\cos i\,\langle a^{-1/3}\sin^2s\rangle\,e_1`$, which is not zero. The other horizontal component vanishes by symmetry. Choose $`c_1`$ small, then $`e`$ small. ∎

So transversal pushes make the orbit precess at a rate proportional to $`e`$, like the nodes of a satellite orbit. The orbit stays near $`S`$ and is stable modulo rotations, which is all that Theorems 3 and 4 claim. Numerical integration agrees with the predicted shift of the node, for $`c_1=2`$, energy squared 2, inclination $`i=45^\circ`$ and a start at the node ($`a(0)=3`$):

| push speed | bounces | turn of the node at time 2/e | predicted limit |
|---|---|---|---|
| 0.20 | 776 | -0.30808 | -0.30227 |
| 0.10 | 6298 | -0.30338 | -0.30227 |
| 0.05 | 50557 | -0.30256 | -0.30227 |

## 8. A weaker notion of invariance is not enough

**Theorem 8.** With (I-weak) in place of (I), strict SEC and DEC do not imply (R1) or (R3).

*Example.* Glue flat space $`\{l<0\}`$ to the vacuum Taub metric $`-q^{-2/3}dt^2+q^{4/3}(dx^2+dy^2)+dq^2`$, $`q=1-l`$, $`0\le l<1`$, along the plane $`l=0`$, $`q=1`$. Here $`K^-=0`$ and $`K^+(u,u)<0`$ for every timelike $`u`$, $`\sigma=1/(6\pi)`$ and $`P=-1/(24\pi)`$. Geodesics of $`S`$ slide inside $`S`$. On the flat side there is no force: a particle leaving $`S`$ downward at any speed $`s>0`$ goes away along a straight line for ever, so (R1) and (R3) fail. (Over a fixed time $`T_0`$ such a particle is still close to $`S`$ if $`s`$ is small.) $`K^++K^-`$ is not zero, so $`S`$ is not invariant in the averaged sense. ∎

This example uses the words "or zero" in (I-weak): $`K^-=0`$. If $`K^+(u,u)<0<K^-(u,u)`$ for all timelike $`u`$, the force points to $`S`$ on both sides whatever the stress is, and (R1) holds trivially. The example does not satisfy the thesis's sense of "invariant" either, since a zero force has no sign. The thesis already noted that a condition of this kind is needed.

## 9. Summary table

$`S`$ is invariant in sense (I), and the energy condition refers to the velocities along the orbit.

| Reading | strict SEC on the orbit | equality somewhere on the orbit |
|---|---|---|
| (R1) restoring force | true (Theorem 1) | not implied, the force can point away (Theorem 5) |
| (R2) finite time | true (Theorem 2a); distance to the layer also controlled for a long time (Theorem 2c) | not implied ([Theorem B](two-sided-and-equality.md)) |
| (R3) all time, distance to the layer | true under Theorem 3 or 4; false for some orbits unstable inside the layer (Theorem 6); open for general orbits stable inside it | not implied (Theorem 5) |
| (R4) all time, distance to the orbit | true modulo symmetry under Theorem 3 or 4; false modulo time translations only, even if stable inside the layer (Theorem 7) | not implied (Theorem 5) |
