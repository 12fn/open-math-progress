# Proof

**Who wrote this.** Sections 1 and 2 are by the AI agent (Claude) that wrote the first proof, with the closed form for $`G`$ from the AI referee (Claude). Section 3 is the referee's own theorem and proof. A second AI referee (Claude) has read sections 3 and 4 and found no gap. The supervising AI session read it by hand, see [SECOND-READING.md](audit-opus/SECOND-READING.md). The remark in section 4 was added when this page was put together, and the first referee has not read it.

**Notation.** $`g(m)`$ is the number of rooted Greg trees with $`m`$ named vertices, and $`g_k(m)`$ the number of those whose root has $`k`$ children. $`R_k(m)=g_k(m)/g(m)`$. Throughout

```math
r=2e^{-1/2}-1=0.21306\ldots,\qquad\text{so that}\qquad\frac{1+r}2=e^{-1/2}.
```

$`[x^m]F`$ is the coefficient of $`x^m`$ in the power series $`F`$.

## 1. The generating function

Let $`G(x)=\sum_{m\ge1}g(m)x^m/m!`$. A tree is a root with a set of subtrees. The root is either named, with any set of subtrees, or nameless, with at least two. So

```math
G=xe^G+(e^G-1-G),\qquad\text{that is}\qquad x=(1+2G)e^{-G}-1.\qquad\text{(E)}
```

The trees with root degree $`k`$ have the generating functions

```math
T_1=xG,\qquad T_k=(1+x)\frac{G^k}{k!}\quad(k\ge2).
```

**Closed form.** Let $`W_0`$ be the principal branch of the Lambert function, the inverse of $`w\mapsto we^w`$. Put $`w=-\frac12-G`$. Then (E) becomes $`we^w=-(1+x)/(2\sqrt e)`$, and $`x=0`$, $`G=0`$ corresponds to $`w=-\frac12>-1`$. So

```math
G(x)=-\tfrac12-W_0\!\left(-\frac{1+x}{2\sqrt e}\right).
```

$`W_0`$ is analytic outside the ray $`(-\infty,-1/e]`$. Its argument lies on this ray exactly when $`x`$ is real and $`1+x\ge2/\sqrt e=1+r`$. **So $`G`$ is analytic in the whole plane outside the ray $`[r,\infty)`$.**

## 2. The limits

> **Theorem 1.** $`R_1(m)\to2e^{-1/2}-1`$, and $`R_k(m)\to2e^{-1/2}\dfrac{(1/2)^{k-1}}{(k-1)!}`$ for each fixed $`k\ge2`$. The limits add up to 1.

*Proof.* Put $`\psi(u)=(1+2u)e^{-u}-1`$, so $`x=\psi(G)`$. We have $`\psi'(u)=(1-2u)e^{-u}`$, $`\psi(\frac12)=r`$, $`\psi'(\frac12)=0`$ and $`\psi''(\frac12)=-2e^{-1/2}\ne0`$. So near $`x=r`$

```math
G=\tfrac12-c\sqrt{1-x/r}+O(|1-x/r|),\qquad c>0.
```

By the transfer theorem of singularity analysis, $`[x^m]G\sim c'\,r^{-m}m^{-3/2}`$ with $`c'>0`$. For fixed $`k`$, $`T_k`$ is a polynomial in $`x`$ and $`G`$. So it is analytic in the same region and has a singularity of the same type. The coefficient of $`-c\sqrt{1-x/r}`$ is multiplied by $`\partial T_k/\partial G`$ at $`(x,G)=(r,\frac12)`$, which is

```math
r\quad(k=1),\qquad(1+r)\frac{(1/2)^{k-1}}{(k-1)!}\quad(k\ge2).
```

These are the limits of $`R_k(m)=[x^m]T_k/[x^m]G`$. Their sum is $`r+(1+r)(e^{1/2}-1)=(1+r)e^{1/2}-1=1`$. ∎

For $`k=2`$ the limit is $`(1+r)/2=e^{-1/2}`$. Since the shares and their limits both add up to 1, the share with more than two branches also converges, to $`1-r-e^{-1/2}`$. This gives the two other constants in the README:

```math
\frac{1-r-e^{-1/2}}{e^{-1/2}}=2e^{1/2}-3,\qquad\frac{e^{-1/2}}{1-r}=\frac1{2(e^{1/2}-1)}.
```

## 3. The bound for every m

> **Theorem 2.** $`R_2(m)<e^{-1/2}`$ for every $`m\ge2`$.

Let $`a_m=[x^m]G`$, $`b_m=[x^m]G^2`$ and $`q_m=a_{m-1}/a_m`$. Since $`T_1=xG`$, $`q_m`$ is also $`R_1(m)`$.

**Step 1, an exact recursion.** Differentiate (E): $`1=(1-2G)e^{-G}G'`$. Since $`e^{-G}=(1+x)/(1+2G)`$,

```math
(1+x)\bigl(G'-(G^2)'\bigr)=1+2G.
```

For $`m\ge2`$ the coefficient of $`x^{m-1}`$ gives $`mb_m+(m-1)b_{m-1}=ma_m+(m-3)a_{m-1}`$. Since $`T_2=(1+x)G^2/2`$, we have $`R_2(m)=(b_m+b_{m-1})/(2a_m)`$, and so

```math
R_2(m)=\frac12+\frac{m-3}{2m}\,q_m+\frac{b_{m-1}}{2m\,a_m}.
```

For $`m\ge3`$ we have $`b_{m-1}\le b_{m-1}+b_{m-2}=2a_{m-1}R_2(m-1)`$. Therefore

```math
R_2(m)\le\frac12+q_m\,\frac{m-3+2R_2(m-1)}{2m}.\qquad\text{(1)}
```

**Step 2, an integral for $`a_m`$.** $`G`$ is analytic outside $`[r,\infty)`$, continuous up to this ray from both sides, and grows only logarithmically. In Cauchy's formula for $`a_m`$, blow the circle up until only the two sides of the ray remain. The values on the two sides are complex conjugates. So for $`m\ge1`$

```math
a_m=\frac1\pi\int_r^\infty\mathrm{Im}\,G(x+i0)\,x^{-m-1}\,dx.
```

On the lower side of its cut, $`W_0=-h\cot h-ih`$ with $`0<h<\pi`$. Putting this into $`we^w=-(1+x)/(2\sqrt e)`$ gives $`\mathrm{Im}\,G(x+i0)=h`$ and

```math
1+x=(1+r)e^{l(h)},\qquad l(h)=\ln\frac h{\sin h}+1-h\cot h.
```

Put $`s=\ln(x/r)`$. As $`h`$ runs from 0 to $`\pi`$, $`s`$ increases from 0 to $`\infty`$ (this follows from Step 3, where $`l'>0`$). With $`\sigma(s)=h/\pi`$,

```math
a_m=r^{-m}A(m),\qquad A(t)=\int_0^\infty e^{-ts}\sigma(s)\,ds.
```

**Step 3, $`\sigma`$ grows slowly.** *Claim:* $`\;s\,\sigma'(s)\le\frac{1+s}2\,\sigma(s)`$.

The power series of $`\ln(h/\sin h)`$ and of $`1-h\cot h`$ contain only powers $`h^{2j}`$ with $`j\ge1`$, with positive coefficients, and converge for $`0\le h<\pi`$. So $`h\,l'(h)\ge2l(h)`$. Let $`\kappa=(1+r)/r`$ and $`E=e^s=x/r=1+\kappa(e^l-1)`$. Then $`\kappa e^l=E-1+\kappa`$, and with $`\ln(1+y)\ge y/(1+y)`$

```math
l=\ln\Bigl(1+\frac{E-1}\kappa\Bigr)\ge\frac{E-1}{E-1+\kappa},\qquad
h\,s'(h)=\frac{\kappa e^l\,h\,l'(h)}E\ge\frac{2l\,(E-1+\kappa)}E\ge2(1-e^{-s}).
```

So

```math
\frac{s\,\sigma'(s)}{\sigma(s)}=\frac s{h\,s'(h)}\le\frac s{2(1-e^{-s})}\le\frac{1+s}2,
```

where the last step is $`(1+s)e^{-s}\le1`$.

**Step 4, a bound for $`q_m`$.** Let $`t\ge1`$. Integrate by parts and use Step 3:

```math
t\int_0^\infty s\,\sigma e^{-ts}ds=\int_0^\infty(\sigma+s\sigma')e^{-ts}ds\le\int_0^\infty\Bigl(\frac32+\frac s2\Bigr)\sigma e^{-ts}ds.
```

The integral on the left is $`-A'(t)`$. So $`-A'(t)/A(t)\le\frac32/(t-\frac12)`$. Integrate from $`m-1`$ to $`m`$. Since $`A`$ is decreasing, for $`m\ge2`$

```math
r\le q_m=r\,\frac{A(m-1)}{A(m)}\le r\left(\frac{m-\frac12}{m-\frac32}\right)^{3/2}.\qquad\text{(2)}
```

**Step 5, induction.** For $`2\le m\le9`$ the exact values of $`R_2(m)`$, from Table 2 of the source, are

```math
\frac13,\ \frac{12}{22},\ \frac{151}{262},\ \frac{2545}{4336},\ \frac{54466}{91984},\ \frac{1417318}{2381408},\ \frac{43472780}{72800928},\ \frac{1536228588}{2566606784}.
```

All are below 0.599.

Now let $`m\ge10`$ and suppose $`R_2(m-1)<e^{-1/2}=(1+r)/2`$. Put $`c=2-r=1.78693\ldots`$ Then $`m-3+2R_2(m-1)<m-c`$, and (1) gives

```math
R_2(m)<\frac12+\frac{q_m}2\Bigl(1-\frac cm\Bigr).
```

By (2),

```math
\ln\Bigl(\frac{q_m}r\Bigl(1-\frac cm\Bigr)\Bigr)\le\frac32\ln\Bigl(1+\frac1{m-\frac32}\Bigr)-\frac cm\le\frac{1.5}{m-1.5}-\frac cm.
```

This is negative as soon as $`m>1.5c/(c-1.5)=9.34\ldots`$ So $`q_m(1-c/m)<r`$, and $`R_2(m)<\frac12+\frac r2=e^{-1/2}`$. ∎

## 4. Remark: how fast

$`R_2(m)=e^{-1/2}-\dfrac r{4m}+O(m^{-2})`$, and $`R_2(m)<R_2(m+1)`$ for all sufficiently large $`m`$.

*Proof.* Near $`r`$, $`G`$ is a convergent power series in $`\sqrt{1-x/r}`$. So $`a_m`$ and $`b_m`$ are $`r^{-m}m^{-3/2}`$ times asymptotic series in $`1/m`$. As in section 2, $`b_m/a_m\to2\cdot\frac12=1`$. Also $`q_m=r(1+\frac3{2m}+O(m^{-2}))`$. Insert this into the formula for $`R_2(m)`$ in Step 1:

```math
R_2(m)=\frac12+\frac r2\Bigl(1-\frac3m\Bigr)\Bigl(1+\frac3{2m}\Bigr)+\frac r{2m}+O(m^{-2})=\frac{1+r}2-\frac r{4m}+O(m^{-2}).
```

$`R_2(m)`$ itself has an asymptotic series in $`1/m`$, so $`R_2(m+1)-R_2(m)=\frac r{4m^2}+O(m^{-3})`$, which is positive for large $`m`$. ∎
