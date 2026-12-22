# Three additions: a centre bar without force, small stars with three ranges, and motions with a centre member under force

> **Status (22 December 2026): written by one AI and checked by another. No human review, no Lean.** The AI referee of [proof.md](proof.md) (Anthropic Claude) found these statements after its report. A second Claude session, which did not take part in that report, then tried to refute each of them, rederived the arguments by hand and wrote its own programs. Everything kept here passed. The last part of section 1.3 (cables and struts) and the interval computation for odd $`n`$ were added by the second session. A third Claude session on our other machine then read this file by hand, tested most of it with its own programs and found no error. All three sessions run the same kind of model, so they may share blind spots. Statements that rest on uncertified floating-point numbers are marked **numerical**. Section 3 was added later. It was written by one AI referee and checked by one more AI session; no human review. The checks described above do not cover it.

Notation is that of [proof.md](proof.md), sections 1 and 5. The radius is 1, $`\gcd(n,v)=1`$, $`s=\sin(\pi v/n)`$, $`d=1-s^2`$, $`x=sH^2/d`$, and $`H_*`$ is the critical height of the star without a centre member.

## 1. Zero offset, with a bar between the centres

Here each centre lies in the plane of its ring, and a bar joins the two centres. The bar carries no force. It still matters for finite motions, because it holds the centres at a fixed distance. The motions in proof.md all move the centres, so they do not answer this case. Assume $`H_*>0`$. If $`H_*=0`$, the star is rigid at every positive height.

| height | star with a centre bar |
|---|---|
| above $`H_*`$ | locally rigid |
| below $`H_*`$ | has a finite motion, even if every member is a bar |
| exactly $`H_*`$ | depends on the star, see 1.3 |

### 1.1 Above the critical height

The star is already locally rigid without the bar (proof.md, section 7). A further condition cannot create a motion.

### 1.2 Below the critical height

Hold the centres fixed. Let the upper ring points rise by $`X_i`$ and the lower ones by $`Y_i`$, and adjust each radius so that the spokes keep their length. As in proof.md, section 5, all lengths can be kept exactly when one analytic function $`\mathcal E(X,Y)`$ is zero. It has no linear part. Its quadratic part is

```math
-(s+x)\big(\langle X_i^2\rangle+\langle Y_i^2\rangle\big)-(1-x)\langle X_iY_i\rangle+(1+x)\langle X_iY_{i+v}\rangle ,
```

where $`\langle\cdot\rangle`$ is the average over $`i`$. Take the wave $`(X,Y)`$ of proof.md, section 5, and use heights $`tX`$ and $`t\beta Y`$. With $`z=s+x`$ and $`M`$ as there,

```math
\mathcal E(tX,t\beta Y)/t^2=-z(1+\beta^2)+2M\beta+O(t).
```

Below $`H_*`$ we have $`M>z>0`$, so the quadratic in $`\beta`$ has two different real roots. At either one the implicit function theorem gives a real analytic $`\beta(t)`$ that solves the equation exactly. The upper points then have vertical speeds that are not all equal, while both centres stand still. A rigid motion that fixes both centres is a rotation about the axis and has no vertical speeds. So this is a true change of shape.

### 1.3 At the critical height

Now $`M=z`$. On each frequency the quadratic part has the block with diagonal $`-z`$ and off-diagonal of size $`\sqrt{\tau+(1-\tau)x^2}`$, where $`\tau`$ is $`\sin^2(\pi\ell v/n)`$ at frequency $`\ell`$. This is less than $`z`$ except at the critical waves. So the quadratic part is negative definite apart from a kernel, which consists of the critical waves. Its dimension is one for even $`n`$ and two for odd $`n`$.

By the splitting lemma, a smooth change of variables turns $`\mathcal E`$ into a function $`F`$ of the kernel variables minus a positive definite quadratic form in the other variables. The construction respects the symmetry of the star under turning the ring by one step. This gives

* **even** $`n`$: turning by one step reverses the sign of the wave, so $`F(t)=c_4t^4+O(t^6)`$,
* **odd** $`n`$ (then $`n\ge5`$): one step multiplies the complex wave amplitude $`w`$ by a primitive $`n`$-th root of unity. The only invariant terms of order at most four are multiples of $`w\bar w`$, which is absent here, and of $`(w\bar w)^2`$. So $`F=c_4(w\bar w)^2+O(|w|^5)`$, and one phase of the wave is enough to find $`c_4`$.

If $`c_4>0`$, a kernel wave of size $`t`$ together with a second-order shift gives simple roots, and the implicit function theorem gives an analytic motion as in 1.2. If $`c_4<0`$, then $`\mathcal E<0`$ at every small nonzero $`(X,Y)`$, so only the starting shape closes up and the star with a centre bar is locally rigid. It is then rigid without being prestress stable.

**Even $`n`$, complete answer.** The square of the wave is constant, so only constant shifts of the two rings respond at second order. The largest fourth-order coefficient is

```math
c_4=\frac{(1-s)(5s^5+4s^4+2s^3+2s^2-2s-2)}{s^3(s-2)(s+1)} .
```

The quintic has exactly one positive root by Descartes' rule, $`s_0=0.695572\ldots`$, and $`c_4>0`$ below it and $`c_4<0`$ above it. No star sits exactly at the root. With $`y=2s`$ the quintic becomes $`5y^5+8y^4+8y^3+16y^2-32y-64`$ up to a factor. It is irreducible over the rationals (computer algebra) and its leading coefficient is 5, so its roots are not algebraic integers, while $`2\sin(\pi v/n)`$ is one. Hence, for even $`n`$ and $`H=H_*>0`$:

* **the star with a centre bar has a finite motion if** $`v/n<0.244849\ldots`$, for example for $`v=1`$ and every even $`n\ge6`$,
* **it is locally rigid if** $`v/n>0.244849\ldots`$, for example $`(n,v)=(4,1),(8,3),(10,3),(12,5)`$.

**Odd $`n`$, computed for** $`n\le61`$. We have no closed formula. The program [checks/centre_bar.py](checks/centre_bar.py) encloses $`c_4`$ in intervals and finds a definite sign for every star. For odd and even $`n\le61`$ together, 287 stars have $`c_4>0`$ and 263 have $`c_4<0`$. For odd $`n`$ the largest $`v/n`$ with a motion is $`12/49`$ and the smallest rigid one is $`13/53`$. Examples:

| star | $`c_4`$, about | at $`H_*`$ with a centre bar |
|---|---:|---|
| (5, 1) | 3.168 | finite motion |
| (7, 1) | 13.107 | finite motion |
| (7, 2) | −0.307 | rigid |
| (9, 2) | 0.882 | finite motion |
| (11, 2) | 3.545 | finite motion |
| (11, 3) | −0.316 | rigid |
| (11, 4) | −0.353 | rigid |

**Cables and struts.** The rigid cases stay rigid if the spokes and crossing cables may also shorten and the struts may also lengthen, as long as the centre member is a bar. To see this, let every member have a slack $`\sigma\ge0`$. In the starting shape the cosine of a plan angle is $`(r^2+q^2+H^2-\ell^2)/(2rq)`$ with in-plane radii $`r=q=1`$ and member length $`\ell`$. Differentiating the closure function gives

| slack in one member | derivative of $`n\mathcal E`$ |
|---|---:|
| strut of length $`\ell`$ gets longer | $`-\ell`$ |
| crossing cable of length $`\ell`$ gets shorter | $`-\ell`$ |
| spoke gets shorter | $`-(1+s)+(1-s)=-2s`$ |

All are negative, and they stay negative nearby, so $`\mathcal E`$ decreases along the straight path that brings in all slacks at once. So slack only lowers $`\mathcal E`$, which was already negative away from the starting shape. The equation $`\mathcal E=0`$ then forces zero slack and the starting shape. We did not study a centre member that is itself a cable or a strut.

### 1.4 What was checked by computer

* The referee's formula for $`c_4`$ was derived again without its series for the inverse cosine, by solving the length equations order by order. The two agree exactly.
* **Numerical.** For six stars, shapes with both centres fixed were built point by point from coordinates with 50 digits. All lengths hold to better than $`10^{-49}`$ while other distances change by 0.002 or more: (4,1), (6,1), (7,2), (9,2) at 0.5 and 0.99 times $`H_*`$, and (6,1), (8,1) at $`H_*`$.
* **Numerical.** A search over all small height changes, not only near the wave, found the largest value of $`\mathcal E`$ negative for (4,1), (8,3), (7,2), (11,3) and positive for (5,1), (6,1), in agreement with the signs above.

## 2. Three ranges already for 28 points

With a centre member and an outward offset, proof.md gives three separate ranges for $`g=1/\sqrt2`$ and $`n\ge51v`$. With a better choice of $`g`$ smaller stars do the same.

**Exact statement.** For $`v=1`$ and the following $`n`$ and $`g`$, the star is prestress stable on exactly three separate ranges of heights.

| n | 28 | 29 | 30 | 31 | 32 | 33 |
|---|---|---|---|---|---|---|
| g | 0.734 | 0.73 | 0.725 | 0.72 | 0.72 | 0.71 |

The proof is a sign check. [checks/small_stars.py](checks/small_stars.py) finds the signs $`+,-,+,-,+`$ of the exact criterion at five rational heights, in exact arithmetic. That forces four roots, and proof.md, section 3, allows no more. For $`n=28`$ and $`g=0.734`$ the ranges are

```math
(0,H_1)\cup(H_2,H_3)\cup(H_4,\infty),\qquad H_1\approx0.095559,\quad H_2\approx0.165691,\quad H_3\approx2.156999,\quad H_4\approx2.791086 .
```

The exact solver prints certified brackets for these four numbers with `python3 heights.py 28 1 0.734`.

**Numerical.** The offsets that give three ranges for $`v=1`$ are about these.

| n | from g | to g |
|---:|---:|---:|
| 28 | 0.7302 | 0.7374 |
| 29 | 0.7148 | 0.7427 |
| 30 | 0.6999 | 0.7483 |
| 33 | 0.6612 | 0.7625 |

**Numerical.** For all indivisible stars with $`n\le27`$ and any $`v`$, the program [checks/small_star_scan.py](checks/small_star_scan.py) found no offset with three ranges. So 28 may well be the smallest possible number, but we have not proved this.

## 3. Stars with a centre member under force move where the test fails

*Written by one AI referee and checked by one more AI session; no human review.*

**Yes, they move.** Let $`\gcd(n,v)=1`$ and $`g\ne0`$, with equal offsets and the balancing twist, and let $`K>1`$ and $`P(K)`$ be as in [proof.md](proof.md), section 3. **At every height with $`P(K)<0`$ the star has a real analytic motion that keeps the length of every member exactly, the centre member included, and changes the shape from the first moment.** This holds even if every member is a bar.

Together with proof.md, section 7, which also applies with a centre member, this decides local rigidity for every $`g\ne0`$: the star is locally rigid if $`P(K)>0`$ and moves if $`P(K)<0`$. Only the heights with $`P(K)=0`$ remain, at most four for each star and offset.

For the example $`n=4`$, $`v=1`$, $`g=-0.21`$ of the [README](README.md), the star moves at every height between $`H_1\approx0.45224626`$ and $`H_2\approx0.60347028`$.

*The mechanism is known.* X. Li, M. Leonte, C. D. Santangelo and M. Holmes-Cerfon, [arXiv:2503.14807](https://arxiv.org/abs/2503.14807), Theorem 1, show that a bar framework is flexible at a nondegenerate saddle point of one length under the other constraints, if those are independent. We check what is needed for these stars. We also use a little less: one positive and one negative direction are enough, so a further zero direction does no harm.

### Proof

**Step 1. All length equations but one.** Let $`\omega`$ be the balanced stress of proof.md, section 1. It is unique up to a factor, and here every member carries force. For a displacement $`V`$ of the points let $`\Delta(V)`$ be the list of changes of the squared lengths, one for each member:

```math
\Delta_{ij}(V)=2(P_i-P_j)\cdot(V_i-V_j)+|V_i-V_j|^2 .
```

Let $`R`$ be the linear part. A list of numbers is orthogonal to the image of $`R`$ exactly when it is a balanced stress. So the image of $`R`$ is the hyperplane $`\omega^\perp`$. By balance the linear part cancels in the weighted sum, and

```math
\sum_{ij}\omega_{ij}\Delta_{ij}(V)=Q(V)\qquad\text{for every displacement }V.\qquad\text{(1)}
```

Choose a complement $`Z`$ of $`\ker R`$. Then $`R`$ maps $`Z`$ one to one onto $`\omega^\perp`$. By the implicit function theorem, for each small $`k\in\ker R`$ there is exactly one small $`\psi(k)\in Z`$ for which the part of $`\Delta(k+\psi(k))`$ in $`\omega^\perp`$ is zero. The map $`\psi`$ is analytic, and $`\psi(k)=O(|k|^2)`$ since $`Rk=0`$. What is left of $`\Delta`$ is a multiple of $`\omega`$. By (1) it is zero exactly when

```math
\mathcal F(k):=Q(k+\psi(k))=Q(k)+O(|k|^3)=0.\qquad\text{(2)}
```

**Step 2. The form takes both signs on $`\ker R`$.** Take the velocities of proof.md, section 2, with zero-mean angular parts $`\alpha,\beta`$ and vertical parts $`k\alpha,k\beta`$ (there $`k`$ is a number). All of them are in $`\ker R`$. On each wave $`Q`$ is given by a 2 by 2 Hermitian block with diagonal $`D>0`$.

* *Negative.* We have $`P(K)=aT^6\Phi`$, and $`\Phi`$ is $`L^2`$ times the determinant of the block at $`t=b`$, with $`L,T>0`$ (here $`t`$ is the frequency variable of proof.md, not time). So $`P(K)<0`$ says that this determinant is negative. The block then has a negative direction. The Hermitian energy is the sum of the energies of the real and imaginary parts, so one of these is a real $`k_-`$ with $`Q(k_-)<0`$.
* *Positive.* Take $`\beta=0`$ and any $`\alpha\ne0`$ with mean zero. This gives $`k_+`$ with $`Q(k_+)=D\sum\alpha_i^2>0`$.

**Step 3. A null direction with a simple root.** The function $`\mu\mapsto Q(k_-+\mu k_+)`$ is a quadratic polynomial with positive leading and negative constant coefficient. So it has a simple real root $`\mu_0`$. Put $`k_0=k_-+\mu_0k_+`$. Then

```math
Q(k_0)=0,\qquad Q(k_0,k_+)\ne0 ,
```

where $`Q(\cdot,\cdot)`$ is the polarized form. The second fact says that the root is simple. Rigid velocities pair to zero with every velocity (proof.md, section 1). So $`k_0`$ is not a rigid velocity.

**Step 4. The motion.** Put $`k=t(k_0+\mu k_+)`$ in (2) and divide by $`t^2`$. The quotient is analytic in $`(t,\mu)`$ and equals

```math
2\mu\,Q(k_0,k_+)+\mu^2Q(k_+)+O(t).
```

At $`t=0`$ it has a simple root at $`\mu=0`$. By the implicit function theorem there is an analytic $`\mu(t)`$ with $`\mu(0)=0`$ that solves (2) for all small $`t`$. With $`k(t)=t(k_0+\mu(t)k_+)`$, the displacement $`k(t)+\psi(k(t))`$ keeps every length. Its velocity at $`t=0`$ is $`k_0`$. A motion that only moves the star as a whole starts with a rigid velocity, so this one changes the shape. ∎

**What this does not cover.** At a height with $`P(K)=0`$ the form has no negative direction in the critical waves, only a zero direction, and the argument stops. This happens at the ends of a gap and at an isolated excluded height such as the one for $`n=4`$, $`|g|=g_0`$. A finite answer there needs terms of higher order, as in section 1.3.

**Numerical.** The checking session built such shapes from raw coordinates with every member a bar, at ten heights with $`P(K)<0`$ for the stars (4,1), (5,1), (7,2), (9,2), (16,3) and (28,1). All squared lengths agree to $`4\cdot10^{-15}`$ while another squared distance changes by at least 0.0027. At seven heights with $`P(K)>0`$ the same program finds no such shape. The program is [second-reading/star_motions.py](second-reading/star_motions.py).
