# Sharp error bounds for full-availability overflow

The proof has three parts. Sections 1–5 give the sharp upper bound at critical load by comparing the reciprocal of a mean idle count with a square root. Sections 6–9 give the sharp lower bound and locate the sign change in the error. Sections 10–15 treat other loads. The first part is self-contained and suffices for Chan and Wong's conjecture.

This text was written by an AI, read by two AI referees and corrected afterwards. No human has reviewed it. See [README.md](README.md) for the result in plain words.

## 1. Statement and identification of the model

We use the homogeneous Poisson setting of [Y.-C. Chan and E. W. M. Wong, *Blocking Probability Evaluation for Non-Hierarchical Overflow Loss Systems*, IEEE Transactions on Communications 66(5) (2018), 2022–2036](https://doi.org/10.1109/TCOMM.2017.2784450) ([author copy](https://yinchi.dev/papers/ChanBlocking2018.pdf)), §§III-A, IV, VI-A, VII-B and Appendix B–C. There are $`G`$ groups of $`N`$ servers each, for positive integers $`G,N`$. Fresh requests of type $`g`$ form independent Poisson streams of rate $`\lambda`$ per group. A request tries its own group first, then tries distinct other groups in random order until served or until it has tried $`k`$ groups. A full group is passed over immediately. Failure at all attempts clears the request. Service times are independent unit-mean exponentials. Take full availability $`k=G`$ and critical loading $`\lambda=N`$ Erlangs per group.

Write $`E(n,a)=(a^n/n!)/\sum_{i=0}^n a^i/i!`$, putting capacity first (the paper puts load first). The total number busy has birth rate $`G\lambda`$ below $`GN`$ and death rate $`i`$ in state $`i`$. Local balance gives the truncated Poisson law. The stationary lost rate is the total input rate times the probability of the top state, by state-independent fresh arrival intensities. Hence $`B=E(GN,G\lambda)`$.

By Proposition 3, IESA equals OPCA here. In the notation of the appendix, dropping the OPCA superscripts, the algorithm is exactly

```math
A_0=\lambda,\qquad b_j=E(N,A_j)\quad (19),\qquad
 A_{j+1}=\lambda+A_j b_j\quad (22),\qquad
 \widehat B=B^{\rm IESA}=1-\frac{A_{G-1}(1-b_{G-1})}{\lambda}\quad (21).
```

The last index is $`k-1=G-1`$. These are per-group loads. The terminal load is evaluated before a further update.

**Theorem 1.** For all positive integers $`N,G`$, at critical load,

```math
R_{N,G}:=B/\widehat B < 2/\sqrt\pi < \sqrt 2,\qquad
 \lim_{G\to\infty} R_{N,G}=2/\sqrt\pi
```

uniformly in $`N`$. Thus the supremum over $`G`$ for **each** $`N`$ is exactly $`2/\sqrt\pi`$, never attained. This proves Conjecture 1. We also give the other order of limits.

**What was known for $`N=1`$.** The bounds $`1\le R_{1,G}\le\sqrt2`$ are due to [Wong, Moran, Zalesky, Rosberg and Zukerman (2013)](https://doi.org/10.1080/15326349.2013.783284), Theorem 1 and §5. [Chan's thesis (2016)](https://www.ee.cityu.edu.hk/~zukerman/Yin_Chi%27s_PhD_Thesis.pdf), p. 42, states the limit $`2/\sqrt\pi`$ (Corollary 4.1, for the reciprocal ratio) and conjectures $`R_{1,G}\le2/\sqrt\pi`$ for every $`G`$ (Conjecture 4.1). For $`N=1`$ this page therefore adds a proof of that conjecture, with strict inequality, and strict monotonicity in $`G`$. See [PRIOR_WORK.md](PRIOR_WORK.md).

## 2. The normalized iteration

Use $`h=1/\sqrt N`$. At load $`A=N+u\sqrt N`$, $`u\ge0`$, let $`D`$ be the number idle in an isolated Erlang loss group, with probabilities proportional to

```math
w_i=\frac{N(N-1)\cdots(N-i+1)}{A^i},\quad 0\le i\le N.
```

Its mean is $`d=N-A(1-E(N,A))`$, by shifting the busy-count sum. Define

```math
p=p_h(u)=h d,\qquad q=q_h(u)=1/p,\qquad y=u+2h.
```

All are strictly positive. Using one-based indices, set $`u_1=0`$, $`u_g=h(A_{g-1}-N)`$, and write $`p_g=p_h(u_g), q_g=q_h(u_g), y_g=u_g+2h`$. At $`\lambda=N`$, (22) adds exactly $`d`$ to the current load, and (21) gives $`d/N`$. Thus

```math
u_{g+1}=u_g+p_g,\qquad \widehat B=h p_G,\qquad
 R_{N,G}=\frac{q_G}{\sqrt G\,J(h/\sqrt G)},\qquad
 J(1/\sqrt m)=\frac{1}{\sqrt m\,E(m,m)}.
\qquad\text{(1)}
```

Here and below $`c=\sqrt{\pi/2}`$. For real $`h\ge0`$ extend the notation by

```math
\phi_h(t)=\int_0^t\frac{v}{1+hv}\,dv,\quad
 I_h(u)=\int_0^\infty e^{-ut-\phi_h(t)}\,dt,\quad J(h)=I_h(0).
```

Expanding the polynomial and integrating termwise gives
$`1/E(N,A)=A\int_0^\infty e^{-Az}(1+z)^N dz`$.
Substitution $`z=ht`$ gives $`1/E=A h I_h(u)`$ since
$`\phi_h(t)=(ht-\log(1+ht))/h^2`$ for $`h>0`$. In particular

```math
p_h(u)=1/I_h(u)-u,\qquad q_1=J(h).
\qquad\text{(2)}
```

We will use

```math
c+2h/3\le J(h)\le c+h.\qquad\text{(3)}
```

Indeed, with $`s=\sqrt{2\phi_h(t)}`$ the Jacobian is $`s/t+hs`$, lying between $`1+2hs/3`$ and $`1+hs`$. The upper estimate follows from $`s\le t`$. For the lower one, $`s\ge t/(1+ht/3)`$ follows by integrating
$`2t/(1+ht)\ge 2t/(1+ht/3)^3`$.
The change of variable runs from zero to infinity. Integrate against $`e^{-s^2/2}`$ to get (3).

## 3. Bounds for the mean idle count

Put $`F_k=\sum_i\binom{i}{k}w_i`$ and $`r_k=hF_{k+1}/F_k`$ for $`0\le k\le N`$, so $`r_0=p`$, $`r_N=0`$. The ratios are nonincreasing in $`k`$. Here is a proof. The coefficients $`a_k(t)`$ of $`z^k`$ in $`\sum_i w_i(z+t)^i`$ are strictly log-concave at $`t=0`$, since consecutive weight ratios decrease. For $`1\le k<N`$,

```math
(a_k^2-a_{k-1}a_{k+1})'=(k+2)(a_k a_{k+1}-a_{k-1}a_{k+2})
```

by $`a_k'=(k+1)a_{k+1}`$, taking missing coefficients as zero. As long as all the gaps are nonnegative the right side is nonnegative by ordered ratios. A first zero of any gap at positive time is therefore impossible. Set $`t=1`$.

Using $`A w_{i+1}=(N-i)w_i`$ and Pascal's formula gives

```math
A F_{k+1}=(N-k)F_k+(N-2k-2)F_{k+1}-(k+2)F_{k+2}.
```

In fact one sums $`(N-i)(\binom{i}{k}+\binom{i}{k+1})w_i`$ and uses $`i\binom{i}{j}=j\binom{i}{j}+(j+1)\binom{i}{j+1}`$. Consequently

```math
r_k=\frac{1-kh^2}{u+(2k+2)h+(k+2)r_{k+1}}\quad(0\le k<N),
 \qquad q=y+2r_1,\qquad y\le q\le y+2p.\qquad\text{(4)}
```

All $`r_k`$, in particular $`p`$ and $`r_1`$, are nonincreasing in $`u`$. Indeed $`(k+1)r_k/h`$ is the mean of $`i-k`$ under weights $`\binom{i}{k}w_i`$, whose derivative in $`A`$ is minus the variance divided by $`A`$. Thus

```math
p\le 1/(c+2h/3)<4/5,\qquad q_{g+1}\le q_g+1/q_g.\qquad\text{(5)}
```

When $`0<h\le 3/10`$, we also have

```math
q\ge y+p.\qquad\text{(6)}
```

Indeed (4) and $`r_2\le r_1`$ give

```math
1-h^2=r_1(y+2h+3r_2)\le r_1(1/p+2h+r_1).
```

If $`r_1<p/2`$, this implies $`1<2h^2+2hp+p^2/2\le 98/100`$, a contradiction.

## 4. Sharp upper comparison

We show for $`g\ge2`$ that

```math
q_g\le T_g=\sqrt{2g}+3h/4.\qquad\text{(7)}
```

This suffices since $`(2/\sqrt\pi)\sqrt g J(h/\sqrt g)\ge\sqrt{2g}+4h/(3\sqrt\pi)>T_g`$ by (3). At $`G=1`$ the estimate is exact. The elementary constants used here follow from $`3.14<\pi<22/7`$, in particular $`5/4<c<627/500`$.

**Case $`h\le3/10`$.** Set $`Y(t)=t-2/t`$. We prove $`y_g\le Y(T_g)`$ for $`g\ge2`$. This implies (7), because $`Y(q_g)\le y_g`$ by (4) and $`Y`$ increases. Initially

```math
y_2\le 2h+1/(5/4+2h/3)\le Y(2+3h/4).
```

For the last inequality the derivative of the left side is at least $`2-32/75`$, that of the right side at most $`9/8`$, and at $`h=3/10`$ one has $`3/5+20/29<89/40-80/89`$.

By (6), $`y_{g+1}(y_{g+1}-y_g)\le 1`$. Thus $`y_{g+1}\le(y_g+\sqrt{y_g^2+4})/2`$, increasing as a function of $`y_g`$. For $`t=T_g`$, let $`v=\sqrt{t^2+2}\le T_{g+1}`$. We claim

```math
Y(v)(Y(v)-Y(t))\ge 1.
```

Using $`Y(v)=t^2/v`$ and $`Y(v)-Y(t)=2(1+2/(tv))/(v+t)`$, the left side is $`2t(tv+2)/(v^2(v+t))`$. As $`v^2=t^2+2`$, we have $`2t(tv+2)-v^2(v+t)=(t^2-2)(v-t)`$, which is nonnegative since $`t^2\ge2`$. Hence the positive root at $`Y(t)`$ is at most $`Y(v)`$, completing induction.

**Case $`3/10\le h\le1`$.** Put $`f(x)=x+1/x`$, increasing and convex for $`x\ge1`$. By (3) and (5), $`q_g\le f^{\circ(g-1)}(627/500+h)`$. For $`g=2,3`$, subtract $`3h/4`$ from this last bound. The result is convex in $`h`$, so its maximum is bounded using just the two endpoints. The entries below are rational upper bounds obtained by substitution and cross multiplication.

| $`h`$ | $`f(627/500+h)-3h/4`$ | $`f^{\circ2}(627/500+h)-3h/4`$ |
|---|---:|---:|
| $`3/10`$ | $`<1973/1000`$ | $`<2428/1000`$ |
| $`1`$ | $`<1948/1000`$ | $`<2319/1000`$ |

These are less than $`2,\sqrt6`$ respectively. For $`g\ge3`$ the difference $`\sqrt{2g+2}-\sqrt{2g}\le\sqrt8-\sqrt6<9/20\le3h/2`$, so $`T_g\ge(\sqrt{2g+2}+\sqrt{2g})/2`$. Hence $`f(T_g)\le T_{g+1}`$. Now (5) proves (7). This completes the upper bound without exceptional pairs.

## 5. Limits and sharpness

By (4) and the update,

```math
2-3p_g^2\le y_{g+1}^2-y_g^2=2-4r_1(u_g)p_g+p_g^2\le 2+p_g^2.
```

As $`p_g<4/5`$ this increment exceeds $`2/25`$, so $`p_g^2\le 1/y_g^2\le25/(2(g-1))`$ for $`g\ge2`$. Summing and using $`y_1\le2`$ yields $`y_G^2=2G+O(\log(2G))`$ with absolute constants. Moreover $`0\le q_G^2-y_G^2\le 2p_G(2q_G)=4`$. From (1) and (3),

```math
R_{N,G}=\frac{2}{\sqrt\pi}+O\left(\frac{\log(2G)}G+\frac{1}{\sqrt{NG}}\right).
```

This proves the asserted uniform limit and supremum.

For fixed $`G`$, set $`U_1=0`$ and

```math
U_{j+1}=1/I_0(U_j),\qquad
 I_0(u)=e^{u^2/2}\int_u^\infty e^{-s^2/2}ds.
```

If $`h\to0`$, $`u\to U`$ with $`u\ge0`$, the integrand in $`I_h(u)`$ is dominated for $`h\le1`$ by $`(1+t)e^{-t}`$. Dominated convergence and (2) imply $`u_j\to U_j`$ by finite induction. Since $`U I_0(U)<1`$ for $`U\ge0`$ by direct integration against $`e^{-Ut}`$ for $`U>0`$, all limiting increments are positive. Thus

```math
R_{\infty,G}:=\lim_{N\to\infty}R_{N,G}
 =\frac{1}{c\sqrt G\,(U_{G+1}-U_G)}.
\qquad\text{(8)}
```

The uniform error estimate passes to these limits, so both iterated limits equal $`2/\sqrt\pi`$.

## 6. The lower side and monotonicity

**Theorem 2.** For every positive integer $`N`$, $`R_{N,G}`$ increases strictly in $`G`$ from $`G=2`$ onwards. It is 1 at $`G=1`$, strictly above 1 for $`G\ge3`$, and strictly below 1 at $`G=2`$ except for $`R_{1,2}=1`$. Its minimum over $`G`$ is therefore $`R_{N,2}`$. The **sharp global lower bound** is

```math
R_{N,G}> L=R_{\infty,2}
 =\frac{1}{\sqrt\pi\left(1/I_0(1/c)-1/c\right)},\qquad
 0.9935071743<L<0.9935071744.\qquad\text{(9)}
```

It is approached at $`G=2`$, $`N\to\infty`$. For instance at $`G=N=2`$, (22) gives $`A_1=14/5`$, (21) gives $`60/193`$, and $`E(4,4)=32/103`$, so the ratio is $`1544/1545`$. At $`N=1,G=2`$ the final load is $`3/2`$ and both probabilities are $`2/5`$.

This part of the proof uses [certify.py](checks/certify.py), a finite verification in integer arithmetic. Theorem 1 is independent of it.

### Two further integral bounds

We will use

```math
J(h)\le c+2h/3+c h^2/9,\qquad J(h)-J(b)\ge2(h-b)/3\quad(0\le b\le h).\qquad\text{(10)}
```

To see both, write $`x(v)`$ for the inverse of $`x\mapsto\sqrt{2(x-\log(1+x))}`$ on the nonnegative axis. The Jacobian in §2 is $`f(hs)`$, where $`f(v)=x'(v)=v+v/x(v)`$, extended by $`f(0)=1`$. By §2, $`f(v)\ge1+2v/3`$, so $`x(v)\ge v+v^2/3`$. Consequently

```math
f(v)\le v+1/(1+v/3)\le1+2v/3+v^2/9.
```

Differentiating gives for $`v>0`$

```math
f'(v)=\frac{f(v)}v\left(1-(v/x(v))^2\right)
 \ge\frac{1+2v/3}{v}\left(1-(1+v/3)^{-2}\right)\ge 2/3.
```

Integrate the bounds for the Jacobian and its differences against $`e^{-s^2/2}ds`$, using $`\int_0^\infty s^2 e^{-s^2/2}ds=c`$.

### What the verifier establishes

Here $`a=1-h^2`$ and $`z_g=\sqrt g J(h/\sqrt g)`$. Section 8 gives the full certification method. For every positive integer $`N`$ the checks give

```math
\begin{split}
 &R_{N,2}<1\ (N\ge2),\qquad R_{N,3}>1,\qquad
 R_{N,g+1}>R_{N,g}\quad(2\le g<25),\\
 &y_{25}\ge6,\qquad y_{25}^2+6a+1/2\le 50+5h.
 \end{split}\qquad\text{(11)}
```

They give the numerical enclosure in (9), and $`R_{N,2}>L`$ for $`N\le 10^6`$. Section 9 proves this last inequality for all remaining $`N`$. Thus only the continuation in $`G`$ needs proof here.

## 7. Continuation from 25 to infinity

First, for $`g\ge25`$ we have

```math
y_g\ge6,\qquad y_g^2+6a+1/2\le 2g+h\sqrt g.\qquad\text{(12)}
```

Indeed $`y_g`$ increases. For $`N\ge2`$ and $`y\ge6`$, (4) gives

```math
r_1\ge \frac{1/2}{y+2h+3p}\ge \frac{1}{4y}\ge p/4
```

since $`p\le 1/y`$. Thus the increment of $`y_g^2`$ is at most 2 by §5. For $`N=1`$, $`p=1/y`$, $`y_1=2`$, and the increment is $`2+1/y^2`$, so $`y_g^2\ge2g+2`$. The excess is at most $`1/(2g+2)\le\sqrt{g+1}-\sqrt g`$. This proves (12) from (11).

Fix $`g\ge25`$ and abbreviate $`q=q_g,p=p_g,y=y_g`$. For $`N\ge2`$, (4) gives $`r_1=a/(y+2h+3r_2)`$. Its denominator increases by at most $`p`$ on a step since $`r_2`$ is nonincreasing in $`u`$. Both denominators are at least $`y`$, so the decrease in $`r_1`$ is at most $`ap/y^2`$. This holds also at $`N=1`$, when $`r_1=a=0`$. Hence

```math
\frac{q_{g+1}}{q_g}-1\ge\frac{1-2a/y^2}{q^2},\qquad
 \frac{q^2}{1-2a/y^2}\le\frac{(y+2a/y)^2}{1-2a/y^2}
 =y^2+6a+\frac{16a^2}{y^2-2a}\le 2g+h\sqrt g.
```

Here $`16/34<1/2`$ and we used (12).

On the other hand put $`s=h/\sqrt g\le1/5`$ and $`w=\sqrt{1+1/g}`$. By (10),

```math
\frac{z_{g+1}}{z_g}-1=w\frac{J(s/w)}{J(s)}-1
 \le (w-1)\left(1-\frac{2s}{3J(s)}\right)
 \le (w-1)\frac{2}{2+s}<\frac{1}{2g+h\sqrt g}.
```

The middle bound follows from $`3J(s)\le3c+3s\le4+2s`$, and the strict inequality from $`w-1<1/(2g)`$. Since $`R=q/z`$, the comparison proves strict increase.

## 8. Reproducible interval certificate

Run from this folder with Python 3 and its standard library.

```sh
python3 -B checks/certify.py
```

A successful transcript appears in [certificate.txt](checks/certificate.txt). All interval endpoints used for the iteration are integers divided by $`S=10^{18}`$. The script uses positive-denominator floor and ceiling division, integer square roots and exact fractions. In particular, for a positive rational $`b`$, $`\lfloor\sqrt{\lfloor S^2b\rfloor}\rfloor`$ and its successor enclose $`S\sqrt b`$. The bounds for $`c`$ use $`\pi/2=8\arctan(1/5)-2\arctan(1/239)`$, with alternating series through 24 and 25 terms. The identity follows by doubling the angle with tangent $`1/5`$ twice (tangents $`5/12,120/119`$), then subtracting the angle with tangent $`1/239`$ to obtain tangent 1 in the first quadrant.

* **Parameter coverage.** The integer index $`n`$ represents $`h=1/\sqrt n`$, with index 0 reserved for $`h=0`$. Singletons cover $`1\le N<400`$. Starting at $`n=400`$, set $`m=\min(10^6,n+\lfloor n/100\rfloor)`$, cover the closed interval of parameters from index $`m`$ to index $`n`$, then replace $`n`$ by $`m`$ until reaching $`10^6`$. The final interval runs from $`h=0`$ to $`1/1000`$. These 1199 intervals cover all required parameters. Only the endpoints require evaluation.
* **Function values.** For $`z_g`$ at a finite index with $`M=gn<1000`$, start at $`V_0=h`$ and use $`V_j=h+(j/M)V_{j-1}`$ to $`j=M`$. The Erlang formula gives $`V_j=h/E(j,M)`$, so $`V_M=z_g`$. Otherwise use (3) and (10), giving $`c\sqrt g+2h/3`$ with an upper remainder $`ch^2/(9\sqrt g)`$.
* **Idle mean.** At a specified positive input $`u`$, use (4) backwards from depth $`K=400`$ at $`g=2`$, or 160 thereafter. If $`n`$ is positive and at most $`K`$, start at $`r_n=0`$. Otherwise start with $`0\le r_K\le1`$, valid by §3. For each quotient the lower endpoint uses the smallest numerator and largest denominator, and vice versa. For $`h=0`$ this same prescription encloses $`p_0(u)`$ by taking limits at fixed $`K,u`$. Indeed the tail lies in the compact interval $`[0,1]`$ and the finite recursion is continuous there for $`u>0`$. Equation (2) identifies the limit. The certificate uses no convergence assumption about an infinite continued fraction.
* **Propagation over a parameter interval.** For real $`h\ge0`$, $`I_h(u)`$ is nondecreasing in $`h`$ and decreasing in $`u`$. Thus $`p_h(u)`$ decreases in $`h`$, and $`u+p_h(u)=1/I_h(u)`$ increases in $`u`$ and decreases in $`h`$. At each required discrete index, $`p_h(u)`$ also decreases in $`u`$ by §3, including the limit by continuity. For $`h\in[b,d]`$ and $`u_g\in[l,r]`$ this gives the enclosures

```math
p_g\in[p_d(r),p_b(l)],\quad
 u_{g+1}\in[l+p_d(l),r+p_b(r)],\quad
 z_g\in[\sqrt g J(b/\sqrt g),\sqrt g J(d/\sqrt g)].
```

Start with $`u_2=1/z_1`$. For the barrier in (11), bound the left side using $`y\le r+2d`$ and $`a\le1-b^2`$, and the right side using $`h\ge b`$.
* **Comparisons.** Invert the positive product $`p_g z_g`$ with outward rounding. Check the lower endpoint for $`R_{N,g+1}`$ exceeds the upper one for $`R_{N,g}`$ at every indicated step, and compare to 1 and to the separately enclosed value $`L`$ as specified in (11) and below it. The last interval is exempt only from comparison to $`L`$, and $`N=1`$ only from strict comparison of $`R_{N,2}`$ to 1.

The scaled interval for $`L`$ returned by the code is $`[993507174343335514,993507174343618425]`$. The respective minimum positive gaps in the comparisons $`R_2-L,1-R_2,R_3-1,R_{g+1}-R_g`$, in units of $`1/S`$ and with the stated exclusions, are 14056622964851, 647249190938507, 1932667392081149 and 582820523748822.

## 9. Strict comparison with the limiting minimum

We finish (9) for $`0<h\le 1/1000`$. In this section terminating decimals denote exact rationals. Put $`U=1/c`$, $`P=1/I_0(U)-U`$, $`u=1/J(h)`$, and

```math
M_j=\int_0^\infty t^j e^{-Ut-t^2/2}dt.
```

The bounds for $`c,L`$ above give by substitution

```math
1.25331<c<1.25332,\quad .79788<U<.79789,\quad
 P=1/(\sqrt\pi L)<.568,\quad .73219<M_0=1/(U+P)<.73220.
```

Integrating by parts gives $`M_1=1-U M_0`$, $`M_{j+1}=j M_{j-1}-U M_j`$ for $`j\ge1`$. In particular $`.4157<M_1<.4159`$, $`.4003<M_2<.4006`$, $`M_3>.5117`$ and $`M_4<.794`$. Also (3) and (10) give

```math
.424<\frac{2}{3c(c+.001)}\le\frac{U-u}{h}
 \le\frac{2/3+.001c/9}{c^2}<.425.
```

Now $`t^2/2-\phi_h(t)=h\int_0^t v^2/(1+hv)\,dv\ge ht^3/3-h^2t^4/4`$. Applying $`e^x\ge1+x`$ to the exponent difference in the integral gives

```math
I_h(u)\ge M_0+(U-u)M_1+hM_3/3-h^2M_4/4>M_0+.346h.
```

Consequently

```math
p_h(u)<P-h\left(\frac{.346}{.73220(.73220+.000346)}-.425\right)<P-.219h.
```

By (10), $`z_2\le\sqrt\pi+2h/3+ch^2/(9\sqrt2)<\sqrt\pi+.667h`$. Since $`.667\cdot .568<.219\sqrt\pi`$, the product $`p_h(u)z_2<P\sqrt\pi=1/L`$. This proves (9) and completes Theorem 2.

## 10. Varying the offered load

Retain full availability and write $`\lambda=\rho N`$. Denote the ratio from (19), (21), (22) and the true pooled Erlang formula by $`R_{N,G}(\rho)`$. We vary $`\rho>0`$ while keeping fresh arrivals independent Poisson. Zero load gives an undefined ratio.

**Theorem 3.** There is a finite upper bound uniform in $`G\ge1,N\ge1`$ at a fixed $`\rho`$ if and only if $`\rho\ge1`$. Throughout $`\rho\ge1`$, including $`N=1`$,

```math
R_{N,G}(\rho)<K:=2/\sqrt\pi.
```

This constant is sharp even when ranging over strictly overloaded systems, by continuity at critical load and Theorem 1. At any fixed $`\rho>1`$ a smaller optimal constant is attained and can be specified by a finite maximum (§12). For every fixed $`0<\rho<1`$, unboundedness already occurs at $`N=2`$ (§13).

### Reduction for overload

For $`\rho\ge1`$, put $`e=(\lambda-N)/\sqrt N\ge0`$ and reuse the notation of §2 for the orbit with this load. From (22),

```math
u_1=e,\qquad u_{g+1}=u_g+e+p_h(u_g),\qquad
 \widehat B=\frac{\sqrt N}{\lambda}(e+p_h(u_G)).
```

At $`G=g`$ put $`H=h/\sqrt g`$, $`s=e\sqrt g`$. The pooled mean number idle is $`\sqrt{gN}\,p_H(s)`$. Subtract the carried load from the input in both the exact and estimated systems to get

```math
R_{N,g}(\rho)=\frac{s+p_H(s)}{s+\sqrt g\,p_h(u_g)}.\qquad\text{(13)}
```

For the numerator we claim

```math
q_H(s)\ge D:=c+2H/3+.57s.\qquad\text{(14)}
```

In fact the variance formula in §3 gives

```math
(1+Hu)p_H'(u)=-1+(u+H)p_H(u)+p_H(u)^2.
```

To verify it, apply the recurrence of §3 at $`k=0`$ to a group of capacity $`M=H^{-2}`$. Since $`2F_2/F_0=\mathbb E[D_{\rm idle}(D_{\rm idle}-1)]`$, it gives $`M=(u\sqrt M+1)d+\mathbb E[D_{\rm idle}^2]`$, writing $`D_{\rm idle}`$ for this group's idle count with mean $`d`$. Differentiate the mean using $`d'(A)=-\mathrm{Var}(D_{\rm idle})/A`$. Thus

```math
(1+Hs)q_H'(s)=q_H(s)^2-(s+H)q_H(s)-1.
```

Subtracting the line in (14) gives a linear differential equation for $`q_H-D`$, with coefficient $`(q_H+D-s-H)/(1+Hs)`$ and forcing term

```math
\frac{D^2-(s+H)D-1-.57(1+Hs)}{1+Hs}.
```

The numerator is a quadratic with negative leading coefficient and positive constant $`c^2-1.57+cH/3-2H^2/9`$, so it changes sign just once on the positive axis, from positive to negative. After multiplication by the positive integrating factor the difference therefore first increases and then decreases. It starts nonnegative by (3) and is positive for sufficiently large $`s`$ by $`q_H(s)\ge s+2H`$. This proves (14).

The needed estimate for the orbit, with $`g\ge2`$, is

```math
q_h(u_g)/\sqrt g\le T:=\sqrt2+.75H+\alpha s,\qquad
 \alpha=\begin{cases}.865+.24H & s\le1/2,\\1 & s>1/2.\end{cases}\qquad\text{(15)}
```

We prove it in §11. Given (14)–(15), it suffices by (13) to show

```math
T-KD<(K-1)sTD.
```

Indeed this is equivalent to $`s+1/D<K(s+1/T)`$. We have $`T-KD< (\alpha-.57K)s`$ because $`Kc=\sqrt2`$ and $`2K/3>.75`$. Also

```math
.57K+(K-1)(\sqrt2+.75H)(c+2H/3)>.865+.24H.
```

For $`s>1/2`$ instead use

```math
.57K+(K-1)(\sqrt2+1/2)(c+.57/2)>1.
```

Both inequalities follow on inserting $`K>1.128,\sqrt2>1.414,c>1.25`$ and expanding with nonnegative $`H`$. This proves the upper bound, since at $`g=1`$ (21) is exact.

## 11. Comparing the overloaded and critical iterations

Use $`T_g=\sqrt{2g}+.75h`$ and $`Y`$ as in §4. On increasing $`e`$ from 0, the increase of $`u_g`$ lies in $`[0,ge]`$ by induction, since $`u+p_h(u)`$ is increasing and $`p_h(u)`$ is decreasing. The increase of $`q_h(u_g)`$ is at most the same by (4). Thus (7) proves (15) with $`\alpha=1`$. To prove the refinement put

```math
d_g=.865g+.24h\sqrt g.
```

Our goal is $`q_g\le T_g+d_ge`$ for $`g\ge2`$ with $`e\sqrt g\le1/2`$. It suffices to induct through this initial segment. If nonempty then $`e\le 1/(2\sqrt2)<.354`$.

**Small $`h`$, up to $`1/4`$.** We show $`y_g\le Y(T_g)+d_g e`$, sufficient since $`Y(q_g)\le y_g`$ and $`Y'\ge1`$. At $`g=2`$, $`y_2\le2h+1/(1.25+2h/3)+2e`$. We need

```math
Y(2+.75h)-2h-1/(1.25+2h/3)\ge (2-d_2)e.
```

It suffices to replace the right side by $`.354(.27-.24\cdot1.414h)`$. The left side minus this replacement is decreasing by the derivative estimates in §4, and positive at $`h=1/4`$ by direct substitution.

By (6), $`y_{g+1}\le e+F(y_g)`$, with $`F(x)=(x+\sqrt{x^2+4})/2`$. Put $`z=F(Y(T_g))`$, $`Z=F(Y(T_g)+d_g e)`$. Section 4 gives $`z\le Y(T_{g+1})`$, and $`z\le T_g`$ since $`z-1/z=Y(T_g)\le T_g-1/T_g`$. Therefore

```math
Z-z=d_g e\left(1-\frac1{1+zZ}\right),\qquad
 1+zZ\le1+T_g(T_g+d_ge)\le4g.
```

For the last bound use $`d_g\le g`$, $`T_g/\sqrt g<1.55`$, $`e\sqrt g\le1/2`$, and $`g\ge2`$. Since $`1-d_g/(4g)\le 1-.865/4<.865\le d_{g+1}-d_g`$, we get $`e+Z\le Y(T_{g+1})+d_{g+1}e`$ as desired.

**Larger $`h`$, from $`1/4`$ to 1.** As in (5),

```math
q_1\le 1.254+h+e,\qquad q_{g+1}\le f(q_g)+e,\qquad f(x)=x+1/x.
```

Set $`x_1=1.254+h`$, $`x_{j+1}=f(x_j)`$. Convexity as in §4 gives $`x_j\le T_j`$ for $`j=2,3,4`$. For clarity, direct upper bounds for $`x_j-.75h`$ at the two endpoints are

```math
\begin{array}{c|ccc}
 h & j=2 & j=3 & j=4\\\hline
 1/4 &1.982 &2.443&2.823\\
 1&1.948&2.319&2.645
 \end{array}
```

which are less than $`\sqrt{2j}`$. Also $`x_2<2.7`$, $`x_3<3.07`$ by evaluation at 1.

The sensitivity of this upper recursion is controlled by

```math
f(x+Be)-f(x)=Be\left(1-\frac{1}{x(x+Be)}\right).
```

Starting at $`x_1+e`$ and adding $`e`$ after each application of $`f`$ gives $`q_2\le x_2+1.84e`$, since $`2-1/(2.254(2.254+.354))<1.84`$. For $`h\le1/3`$ the same bound with $`1.588`$ replacing $`2.254`$ gives coefficient below $`1.73`$. Thus $`q_2\le x_2+d_2e`$ on both subintervals, since $`d_2\ge1.84`$ for $`h\ge1/3`$. Next

```math
1+1.84-\frac{1.84}{2.7(2.7+1.84\cdot.354)}<2.64,\qquad
 1+2.64-\frac{2.64}{3.07(3.07+2.64\cdot.354)}<3.46.
```

These imply $`q_j\le x_j+d_j e`$ at 3 and 4 since $`d_3\ge2.64,d_4\ge3.46`$.

For $`g\ge4`$, $`f(T_g)\le T_{g+1}`$ as in §4, now using $`\sqrt{10}-\sqrt8<.375\le1.5h`$. Also $`d_g\le g`$, $`T_g/\sqrt g<1.8`$, giving $`T_g(T_g+d_ge)\le5g`$. The same sensitivity identity and $`1-d_g/(5g)<.865`$ give $`f(T_g+d_g e)+e\le T_{g+1}+d_{g+1}e`$. This completes (15).

## 12. Optimal upper constants at individual overloads

For $`\rho>1`$, (4) gives $`p_H(s)\le1/s`$. Also $`u_g\ge ge`$ so $`\sqrt g\,p_h(u_g)\le 1/s`$. Thus by (13)

```math
(1+1/s^2)^{-1}\le R_{N,g}(\rho)\le 1+1/s^2,\qquad
 s^2=Ng(\rho-1)^2.
\qquad\text{(16)}
```

In particular the ratio tends to 1 as the total capacity tends to infinity.

Here is an exact finite formula for the best uniform upper constant at fixed $`\rho>1`$. Let $`b=R_{2,3}(\rho)`$. Then

```math
C(\rho)=\max_{\substack{N\ge1,\ G\ge1\\ NG\le ((b-1)(\rho-1)^2)^{-1}}} R_{N,G}(\rho).
```

In fact $`b>1`$ as checked below. By (16) this finite set includes the witness, and all omitted values are below $`b`$. Thus the best constant is attained and strictly less than $`K`$. The maximum runs over all positive sizes. Restricting it to $`N\ge2`$ gives the best constant for multi-server groups, which can be smaller. For example at $`\rho=2`$ the value $`R_{1,8}\approx1.00123`$ exceeds every ratio with $`N\ge2`$. The largest of those is $`R_{2,6}\approx1.00069`$ (floating point, [refinements.py](checks/refinements.py)). The formula is an effective cutoff, which can be large near criticality.

For the witness use indeterminate $`t=2\rho`$. Represent $`A_j=U/V`$ starting with $`(U,V)=(t,1)`$. Put $`W=U^2+2UV+2V^2`$. Two applications of the simultaneous update

```math
(U,V)\gets(tVW+U^3,VW)
```

implement (22). Recompute $`W`$ at the final pair. By (21) the estimated loss is $`P/(tW)`$ for $`P=tW-2U(U+V)`$. It is positive since the input exceeds 2 and the carried load is at most 2. The true one is $`(3t)^6/Q`$, for $`Q=\sum_{i=0}^6(6!/i!)(3t)^i`$. By multiplication, the coefficients in ascending powers of $`t`$ of

```math
\frac{(3t)^6 tW-PQ}{144t^7}
```

are

```math
(-288,-672,976,8688,24536,44936,61132,65228,55758,38338,
 20962,8868,2745,558,54).
```

The first three terms together are positive for $`t\ge2`$, and the others are positive. The identity can also be verified in 26 integer evaluations since, before division, the two sides have degree at most 25 ($`U,V`$ have degrees at most 9 and 8). See [certify.py](checks/certify.py).

## 13. Unbounded error at every fixed underload

Fix $`0<\rho<1`$, choose $`N=2`$, $`\lambda=2\rho`$, and put

```math
D(x)=x^2+2x+2,\qquad F(x)=\lambda+x^3/D(x).
```

The orbit in (22) starts at $`\lambda`$ and iterates $`F`$. The unique positive fixed point $`A`$ is given by $`\rho=A(A+1)/D(A)`$, since the right side increases strictly from 0 to 1 (its derivative is $`(A^2+4A+2)/D(A)^2`$). The orbit increases strictly to $`A`$ because $`A>\lambda`$, $`F`$ increases, $`F(\lambda)>\lambda`$, and the limit is fixed. Extend the load recursion by one step for convenience. By (21) and (22), the estimated probability for $`G`$ groups is

```math
\widehat B_G=(A_G-A_{G-1})/\lambda>0.
```

By the mean value theorem, $`\widehat B_{G+1}/\widehat B_G\to F'(A)=\gamma=A^2(A^2+4A+6)/D(A)^2`$.

We claim $`\gamma<\beta=(\rho\exp(1-\rho))^2`$. The logarithm of $`\beta/\gamma`$ is

```math
L(A)=\frac{2(A+2)}{D(A)}-\log\frac{A^2+4A+6}{(A+1)^2}.
```

It starts at $`2-\log6>0`$ at zero and tends to 0 at infinity. Its derivative is

```math
\frac{2(4-8A-16A^2-8A^3-A^4)}{D(A)^2(A+1)(A^2+4A+6)}.
```

Thus it first increases, then strictly decreases to zero, proving the claim.

For $`m=2G`$, the true loss satisfies

```math
E(m,m\rho)\ge \exp(-m\rho)(m\rho)^m/m!\ge\beta^G/(\exp(1)m).
```

Here $`\log m!\le\int_1^m\log t\,dt+\log m`$. For any $`\gamma<r<\beta`$ the ratio limit of successive estimates gives $`\widehat B_G=O(r^G)`$ by geometric comparison. Hence $`R_{2,G}(\rho)\to\infty`$. This proves the necessity in Theorem 3. The witness settles the question of a bound uniform over group sizes. Sections 14–15 give the classification for each individual size.

## 14. What happens at fixed group size off criticality

For completeness we give an exact test when only $`G`$ varies, including the equality case of the exponential rates.

**Underload.** Fix $`N\ge1`$ and $`0<\rho<1`$. Write $`m(x)=x(1-E(N,x))`$ for the mean busy count, $`\lambda=N\rho`$, and

```math
F(x)=\lambda+xE(N,x),\qquad m(A)=\lambda,\qquad
 \gamma=E(N,A)(1+N-\lambda),\quad
 \beta=(\rho\exp(1-\rho))^N.
```

The root $`A`$ is unique since $`m`$ increases from 0 to $`N`$, with derivative equal to the variance of the busy count divided by $`x`$, obtained by differentiating the truncated Poisson weights. It exceeds $`\lambda`$. Then

```math
\sup_{G\ge1} R_{N,G}(\rho)<\infty\quad\Longleftrightarrow\quad \gamma\ge\beta.
```

In the finite case the ratio tends to 0 and the best bound is a finite maximum specified below. In the other case it tends to infinity.

Indeed, $`(\log E(N,x))'=(N-m(x))/x`$. Hence

```math
F'(x)=E(N,x)(1+xE(N,x)+N-x)
      = E(N,x)(1+N-m(x)).
```

Thus $`0<F'(x)=1-m'(x)<1`$, and $`F'(A)=\gamma`$. In fact $`F'`$ is nondecreasing. To see this write $`d=N-m(x)`$, and differentiate once more to obtain

```math
x(\log F'(x))'= d-\frac{\mathrm{Var}(D)}{1+d}\ge0.
```

Here $`D`$ is the idle count at load $`x`$. The proof of $`F_2 F_0\le F_1^2`$ in §3 works for any positive load (and $`F_2=0`$ if $`N=1`$). This implies $`\mathbb E[D(D-1)]\le 2d^2`$, giving the displayed sign. The logarithmic derivative of $`F'`$ is at most $`N/\lambda`$ on $`[\lambda,A]`$.

The orbit from $`A_0=\lambda`$ increases to $`A`$, and $`A-A_j\le\gamma^j(A-\lambda)`$ by the mean value theorem. The estimates are again successive increments divided by $`\lambda`$. Each ratio $`\widehat B_{j+2}/\widehat B_{j+1}`$ is $`F'(\xi_j)`$ with $`A_j<\xi_j<A_{j+1}`$, so

```math
b_0\gamma^{G-1}\exp(-M)\le \widehat B_G\le b_0\gamma^{G-1},\qquad
 b_0=E(N,\lambda),\quad M=\frac{N(A-\lambda)}{\lambda(1-\gamma)}.
```

Indeed each logarithmic shortfall from $`\log\gamma`$ is at most $`(N/\lambda)\gamma^j(A-\lambda)`$, and these sum to at most $`M`$.

For $`m=NG`$ we have

```math
\frac{\beta^G}{\exp(1)\sqrt m}\le E(m,m\rho)
 \le \frac{\beta^G}{(1-\rho)\sqrt m}.
```

The Poisson mass at $`m`$ is divided by the probability of at most $`m`$, which lies in $`[1-\rho,1]`$ by Markov's inequality. For the factorial bounds, concavity of $`\log`$ gives

```math
\int_{1/2}^{m+1/2}\log t\,dt\le\log m!
 \le\int_1^m\log t\,dt+\tfrac12\log m
```

using the midpoint and trapezoidal rules respectively. The first integral exceeds $`(m+1/2)\log m-m`$, giving both stated estimates. Combining bounds proves the test. If $`\gamma\ge\beta`$, then

```math
R_{N,G}(\rho)\le C_0/\sqrt G,\qquad
 C_0=\frac{\gamma\exp(M)}{b_0(1-\rho)\sqrt N}.
```

Thus the best bound is the maximum for $`1\le G\le C_0^2`$, since $`G=1`$ gives 1.

There is also **no positive lower bound uniform in both sizes** at any fixed underload. For $`G=2`$, monotonicity of $`F'`$ gives

```math
\widehat B_2\ge b_0 F'(\lambda)\ge b_0^2 N(1-\rho)\ge
 \beta^2(1-\rho)/\exp(2).
```

The pooled upper bound then gives $`R_{N,2}(\rho)\le\exp(2)/((1-\rho)^2\sqrt{2N})\to0`$.

**Overload.** At fixed $`N`$ and $`\rho>1`$, the optimal upper constant is likewise attained at finite $`G`$. To get a cutoff, use §10 notation. From (4)–(5),

```math
q_h(u_j)\le u_j+2h+2p_j\le j(e+4),
```

since $`u_j\le je+.8(j-1)`$ and $`h\le1`$. Choose any $`g`$ with $`\sum_{j=1}^{g-1}1/j>2(e+4)/e`$, possible by harmonic divergence. Then

```math
q_h(u_g)\ge ge+2h+\sum_{j=1}^{g-1}p_j>ge+2h+2/e
 \ge\sqrt g\,q_H(s),
```

the last step by (4) and $`p_H(s)\le 1/s`$. Hence (13) gives $`b=R_{N,g}(\rho)>1`$. By (16), maximizing over $`1\le G\le 1/(e^2(b-1))`$ gives the best bound for this $`N`$. These cutoffs assert finiteness and need not be efficient.

## 15. A unique underload threshold for each size from five onwards

The test in §14 has the following more explicit form.

* For $`1\le N\le4`$, every $`0<\rho<1`$ has $`R_{N,G}(\rho)\to\infty`$ as $`G\to\infty`$.
* For each $`N\ge5`$ there is a unique $`\rho_N\in(0,1)`$ solving $`\gamma=\beta`$ in §14. For $`0<\rho\le\rho_N`$ the ratio tends to zero. For $`\rho_N<\rho<1`$ it tends to infinity.

**Proof.** Parametrize $`\rho=m(A)/N`$ by $`A\in(0,\infty)`$, increasing onto $`(0,1)`$. Write $`m=m(A)`$, $`d=N-m`$, $`b=A-m=A E(N,A)>0`$, $`V`$ for the variance of the busy count, and $`\mathcal D=A\,d/dA`$. From §14,

```math
\mathcal D m=V=m-bd,\quad \mathcal D b=(1+d)b,\quad
 \mathcal D d=-V.
```

Indeed $`V=A(1-F'(A))=A-b(1+d)`$. In computing $`F'`$, hold its additive input parameter fixed.

Let $`\Lambda=\log(\gamma/\beta)`$. Since $`\gamma=E(N,A)(1+d)`$, direct differentiation gives

```math
\mathcal D\Lambda=d-\frac{V}{1+d}-\frac{d V}{m}
 =\frac{m}{1+d}(H-1),\qquad H=\frac{b d(N+d^2)}{m^2}.
```

At a point where $`H=1`$, $`V=m d(1+d)/(N+d^2)`$. Consequently at any such point

```math
\mathcal D\log H
 =1+d-\frac{2V}{m}-\left(\frac1d+\frac{2d}{N+d^2}\right)V
 =\frac{d(1+d)^2(d^2-N)}{(N+d^2)^2}.\qquad\text{(17)}
```

For large $`A`$, the idle weights of §2 give $`d=N/A+O(A^{-2})`$ and $`V=N/A+O(A^{-2})`$ for fixed $`N`$ (only weight 1 at index zero and weight $`N/A`$ at index one matter to first order). Thus

```math
\log\gamma=\log(1-V/A)=-N/A^2+O(A^{-3}),\qquad
 \log\beta=N(\log(1-d/N)+d/N)=-N/(2A^2)+O(A^{-3}).
```

In particular $`\Lambda`$ approaches zero from below. Its derivative must be positive somewhere beyond every sufficiently large $`A`$ by the mean value theorem. Hence $`H>1`$ at arbitrarily large arguments.

Now $`d`$ decreases strictly from $`N`$ to 0. In the part where $`d<\sqrt N`$, every crossing of 1 by $`H`$ would be strictly downward by (17), impossible since $`H>1`$ arbitrarily far to the right. Thus $`H>1`$ on this part. This covers the entire range for $`N=1`$, giving $`\Lambda<0`$ there. For $`N>1`$, $`H\to0`$ at the left endpoint since $`b\sim A^{N+1}/N!`$ and $`m\sim A`$. On the part where $`d>\sqrt N`$, every contact with 1 is strictly upward, so there is at most one. By continuity, $`\Lambda`$ therefore first strictly decreases and then strictly increases, with a possible stationary point at the boundary $`d=\sqrt N`$ that cannot reverse the increase. If there is no earlier crossing, the minimum is at this boundary.

Finally, as $`A\downarrow0`$,

```math
\gamma/\beta\longrightarrow a_N=\frac{(N+1)N^N}{N!\exp(N)}.
```

These numbers increase strictly. For $`N\ge2`$,

```math
\log(a_{N+1}/a_N)=\log(1+1/(N+1))+N\log(1+1/N)-1>1/(N+2)-1/(2N)\ge0
```

by integrating $`1/(1+x)`$ to bound the two logs below by $`x/(1+x)`$ and $`x-x^2/2`$ respectively. For $`N=1`$ the quotient is $`3/\exp(1)>1`$. Direct substitution gives $`a_4<1<a_5`$, using $`2.71<\exp(1)<2.72`$ (sum through $`1/5!`$ and bound the remaining tail by $`7/(6\cdot6!)`$). This initial sign and the turning behavior prove the two claims by §14.
