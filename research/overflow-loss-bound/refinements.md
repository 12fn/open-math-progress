# Four refinements

> **Status.** These four statements and their proofs were written by the AI referee (Anthropic Claude), who had just checked [proof.md](proof.md). One more AI session, the one that built this page (also Claude), rechecked every step by hand and compared the statements with its own program, [refinements.py](checks/refinements.py). It added the argument for two groups in C and a missing step in D. A second AI referee (also Claude, in a separate session on our other machine) then rederived all four and asked only for two changes of wording, which are applied. No human has reviewed it, and no separate search for prior work was made for it.

Notation is that of [proof.md](proof.md). There are $`G`$ groups of $`N`$ servers, and $`R_{N,G}`$ is the true blocking probability divided by the IESA estimate. Put $`h=N^{-1/2}`$, $`c=\sqrt{\pi/2}`$, $`K=2/\sqrt\pi`$, $`a=1-1/N`$ and $`H_n=1+\tfrac12+\cdots+\tfrac1n`$. The load per server is $`\rho`$, and $`\rho=1`$ is critical load.

In words:

* **A.** How fast the ratio approaches its limit $`K`$ as groups are added.
* **B.** At critical load, for a large fixed total number of servers, groups of one server are the worst case: the ratio is largest there.
* **C.** Under heavy overload the estimate is slightly too low with three or more groups, and slightly too high with two groups of at least two servers. With two groups of one server it is exact at every load.
* **D.** With large groups, where the load lies at which the behaviour below capacity changes.

## A. The second term at critical load

**Proposition A.** Uniformly in $`N\ge1`$, as $`G\to\infty`$,

```math
R_{N,G}=K\left[1-\frac{2}{3c\sqrt{NG}}-\left(3-\frac4N\right)\frac{\log G}{8G}+O\left(\frac1G\right)\right].
```

For $`N=1`$ the logarithmic term is positive, for $`N\ge2`$ it is negative.

**Proof.** By §5 of the proof, $`y_g^2=2g+O(\log 2g)`$ and $`y_g^2\ge 2(g-1)/25`$ for $`g\ge2`$, with absolute constants. By (4), $`r_1=a/(y+2h+3r_2)=a/y+O(y^{-2})`$ and $`p=1/(y+2r_1)=1/y+O(y^{-3})`$. So the exact increment is

```math
y_{g+1}^2-y_g^2=2-4r_1p+p^2=2+\frac{1-4a}{y_g^2}+O(y_g^{-3}).
```

The sum of $`y_g^{-3}`$ converges, uniformly in $`N`$. The sum of $`y_g^{-2}`$ up to $`G`$ is $`\tfrac12\log G+O(1)`$. As $`1-4a=-(3-4/N)`$, this gives

```math
y_G^2=2G-\tfrac12\left(3-\tfrac4N\right)\log G+O(1).
```

Next, $`q_G^2=(y_G+2r_1)^2=y_G^2+O(1)`$, since $`r_1y_G\le1`$. Finally $`J(H)=c+2H/3+O(H^2)`$ with $`H^2=1/(NG)`$, by (3) and (10). Insert both in (1). The cross terms are $`O(1/G)`$. ∎

**Numbers.** Take the difference between $`R_{N,G}/K`$ and the terms shown, times $`G`$. It settles near 0.63, 0.91, 0.86, 0.55 and 0.28 for $`N=1,2,5,30,1000`$.

## B. One server per group is the worst case

Chan and Wong observe this in an example with 1,296 servers in total (§VII-B, Fig. 9).

**Proposition B.** There is a number $`M_0`$ such that for every $`M\ge M_0`$, among all ways to write $`M=GN`$ at critical load and full availability, $`R_{N,G}`$ is largest only at $`N=1`$, $`G=M`$.

**Proof.** Let $`C`$ bound the $`O(1/G)`$ term in A, and put $`b_M=1-\tfrac{2}{3c}M^{-1/2}`$, which depends on $`M`$ only.

* For $`N=1`$, $`R/K\ge b_M+(\log M-8C)/(8M)`$, which exceeds $`b_M`$ once $`\log M>8C`$.
* For $`N\ge2`$ we have $`3-4/N\ge1`$. So $`R/K\le b_M-(\log G-8C)/(8G)`$, which is below $`b_M`$ whenever $`\log G>8C`$.

Finitely many values of $`G`$ remain. For each of them we claim $`\sup_N R_{N,G}<K`$. Every single $`R_{N,G}`$ is below $`K`$, so it is enough that the limit $`R_{\infty,G}`$ is below $`K`$ too. At $`G=1`$ the ratio is always 1. For $`G\ge2`$ run §4 of the proof at $`h=0`$. The first step $`y_2=1/c<1=Y(2)`$ is strict, and the increasing map used there preserves strictness, so the limiting $`q_G`$ is strictly below $`\sqrt{2G}`$. Hence $`R/K\le1-\delta`$ for these $`G`$, with some $`\delta>0`$. This is below $`b_M`$ for large $`M`$. ∎

The proof gives no value for $`M_0`$. See [CONJECTURES.md](CONJECTURES.md) for what the numbers suggest.

## C. Heavy load

**Proposition C.** Fix $`G\ge2`$ and let $`e=(\rho-1)\sqrt N\to\infty`$. Uniformly in $`N`$,

```math
\begin{aligned}
R_{N,G}(\rho)-1&=\frac{H_{G-1}+2/G-2}{G^2}\,e^{-4}+O(e^{-5}),&&G\ge3,\\
R_{N,2}(\rho)-1&=-\frac1{16}\left(1-\frac1N\right)e^{-6}+O(e^{-7}),&&G=2.
\end{aligned}
```

The first coefficient is positive for every $`G\ge3`$. So for each fixed $`G`$ there is a number $`e_G`$ such that, for all $`N\ge2`$ with $`(\rho-1)\sqrt N\ge e_G`$, the ratio is above 1 if $`G\ge3`$ and below 1 if $`G=2`$.

**Proof.** Iterate (4) a fixed number of times. Uniformly for $`0<h\le1`$ this gives an expansion of $`p_h(u)`$ in powers of $`1/u`$ whose coefficients are polynomials in $`h`$. It begins

```math
p_h(u)=\frac1u-\frac{2h}{u^2}+\frac{6h^2-2}{u^3}+O(u^{-4}).
```

By (22) the load after $`G-1`$ steps satisfies $`u_G=Ge+H_{G-1}/e+O(e^{-2})`$. Therefore

```math
\sqrt G\,p_h(u_G)=\frac{G^{-1/2}}e-\frac{2hG^{-3/2}}{e^2}+\frac{(6h^2-2)G^{-5/2}-H_{G-1}G^{-3/2}}{e^3}+O(e^{-4}).
```

For the pooled system replace $`u`$ by $`s=e\sqrt G`$ and $`h`$ by $`h/\sqrt G`$:

```math
p_{h/\sqrt G}(s)=\frac{G^{-1/2}}e-\frac{2hG^{-3/2}}{e^2}+\frac{(6h^2/G-2)G^{-3/2}}{e^3}+O(e^{-4}).
```

The first two terms agree and the terms with $`h^2`$ cancel. The difference is $`G^{-3/2}(H_{G-1}+2/G-2)e^{-3}+O(e^{-4})`$. Divide by the denominator of (13), which is $`e\sqrt G\,(1+O(e^{-2}))`$. This gives the first formula. Its coefficient $`H_{G-1}+2/G-2`$ is 0 at $`G=2`$ and $`1/6`$ at $`G=3`$. From $`G`$ to $`G+1`$ it grows by $`(G-1)/(G(G+1))>0`$. So it is positive for $`G\ge3`$.

**Two groups.** Here one has to go on to order $`e^{-6}`$. Two facts reduce this to a finite exact calculation.

* *Degrees.* By (4) and induction, the coefficient of $`u^{-j}`$ has degree at most $`j+1`$ in $`h`$ for $`r_k`$ with $`k\ge1`$, and at most $`j-1`$ for $`p`$. Following this through $`u_2=2e+p_h(e)`$ and (13), the coefficient of $`e^{-j}`$ in $`R_{N,2}-1`$ is a polynomial in $`h`$ of degree at most $`j-2`$. For $`j\le6`$ it is therefore known once it is known at five values of $`h`$.
* *Values.* For fixed $`N`$ the ratio is a rational function of the load $`\lambda=N+e\sqrt N`$. Expanding it exactly in powers of $`1/\lambda`$ for $`N=1,\dots,9`$, [refinements.py](checks/refinements.py) finds $`R_{N,2}-1=-\tfrac1{16}N^2(N-1)\lambda^{-6}+O(\lambda^{-7})`$. As $`\lambda^{-6}=N^{-3}e^{-6}(1+O(1/e))`$, the coefficients of $`e^{-1},\dots,e^{-5}`$ vanish at these nine values, and that of $`e^{-6}`$ is $`-\tfrac1{16}(1-h^2)`$.

So the formula holds for all $`N`$. For $`N\ge2`$ we have $`1-1/N\ge1/2`$, which gives the sign. ∎

The referee's program [ser.py](audit-opus/code/ser.py) finds the same coefficient by computer algebra with $`h`$ as a symbol. The number $`e_G`$ is not explicit. Nothing is proved here about how the ratio changes as the load rises.

## D. Where the threshold below capacity sits

For $`N\ge5`$, §15 of the proof gives a load $`\rho_N<1`$. For $`\rho\le\rho_N`$ the ratio tends to 0 as groups are added. For $`\rho_N<\rho<1`$ it tends to infinity.

**Proposition D.** As $`N\to\infty`$,

```math
(1-\rho_N)\sqrt N\ \longrightarrow\ \kappa=p_0(u_*)\approx2.3157,\qquad p_0(u)=\frac1{I_0(u)}-u .
```

Here $`u_*\approx-2.2861`$ is the only real point at which

```math
\Lambda_0(u)=\log\bigl(p_0(u)(p_0(u)+u)\bigr)+\tfrac12p_0(u)^2
```

changes sign.

**Proof.** Put $`A=N+u\sqrt N`$ with $`u`$ real. This is positive once $`h\lvert u\rvert<1`$. Identity (2) holds for all $`A>0`$.

*Limit of $`p_h(u)`$ for negative $`u`$.* For fixed $`t`$, $`\phi_h(t)`$ increases as $`h`$ decreases. Take $`h_0=1/(2+2\lvert u\rvert)`$. For $`h\le h_0`$ the integrand in $`I_h(u)`$ is at most $`\exp(\lvert u\rvert t-\phi_{h_0}(t))`$. Since $`\phi_{h_0}(t)/t\to1/h_0>\lvert u\rvert`$, this is integrable. By dominated convergence $`p_h(u)\to p_0(u)`$ for every real $`u`$.

*The test in the limit.* In the notation of §14, with $`p=p_h(u)`$,

```math
1-\rho=hp,\qquad E(N,A)=\frac{h(u+p)}{1+uh},\qquad 1+N-\lambda=\frac{h+p}h .
```

So $`\gamma=(u+p)(h+p)/(1+uh)\to p_0(p_0+u)`$, and $`\log\beta=N(\log(1-hp)+hp)\to-\tfrac12p_0^2`$. Hence $`\log(\gamma/\beta)\to\Lambda_0(u)`$ for each $`u`$.

*One sign change.* By §15, for $`N\ge5`$ the function $`\log(\gamma/\beta)`$ is positive to the left of its only root and negative to the right. So $`\Lambda_0`$ cannot be negative at one point and positive at a later one. It is real analytic. It is negative for large $`u`$, where it behaves like $`-1/(2u^2)`$. As $`u\to-\infty`$ it tends to $`+\infty`$, because $`p_0+u\sim e^{-u^2/2}/\sqrt{2\pi}`$ while $`p_0\ge\lvert u\rvert`$. Its zeros are therefore isolated, and it changes sign exactly once, at a point $`u_*`$.

*Conclusion.* For small $`\delta>0`$ we have $`\Lambda_0(u_*-\delta)>0>\Lambda_0(u_*+\delta)`$. So for large $`N`$ the root lies within $`\delta`$ of $`u_*`$. The functions $`p_h`$ are decreasing in $`u`$ and their limit $`p_0`$ is continuous, so they converge uniformly on bounded intervals. Hence $`(1-\rho_N)/h\to p_0(u_*)`$. ∎

**Numbers.** These are floating-point values, not certified. $`(1-\rho_N)\sqrt N`$ is 2.1013, 2.2436, 2.2908, 2.3090 and 2.3120 for $`N=5,20,100,1000,3000`$. So $`\rho_N`$ is about 0.060 at $`N=5`$, 0.498 at $`N=20`$ and 0.771 at $`N=100`$.
