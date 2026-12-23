# Several fares: step widths of every threshold

*AI-generated: written by an AI referee of [proof.md](proof.md), then read line by line by two further AI referees in separate sessions. No human review. There is no Lean formalisation.*

The [source paper](https://arxiv.org/abs/2403.11443) prints its conjecture for two fares only. This file is an extension, not their conjecture. It uses the notation and Sections 2-5 of [proof.md](proof.md).

## Statement

The fares are $`p_1>\dots>p_k>0`$, the rates are $`\lambda_i>0`$, and $`L_j=\lambda_1+\dots+\lambda_j`$. The revenue function satisfies

```math
V_n'=\sum_i\lambda_i(p_i-V_n+V_{n-1})^+,\qquad V_n(0)=0,\qquad V_0=0 .
```

For $`2\le j\le k`$ let $`T^j_n`$ be the zero of $`p_j-(V_n-V_{n-1})`$. With $`n`$ units left and time $`t`$ to go, fare $`j`$ is accepted if and only if $`V_n(t)-V_{n-1}(t)\le p_j`$, that is $`t\le T^j_n`$ (at equality both actions are optimal).

**Theorem E.** Let $`\delta_j=\log(L_j/L_{j-1})/\lambda_j`$. For $`2\le j\le k`$:

- (i) $`T^j_n=\delta_jn+O(1)`$;
- (ii) $`T^j_{n+1}-T^j_n\to\delta_j`$.

The limits do not depend on the prices.

**Not uniform in the prices.** The $`O(1)`$ and the speed of convergence do depend on the prices. For fixed $`n`$ the difference $`V_n-V_{n-1}`$ depends continuously on the prices. So as $`p_j-p_{j+1}\to0`$ both $`T^j_n`$ and $`T^{j+1}_n`$ tend to the threshold time of the problem in which the two fares are merged. The step widths of that problem tend to

```math
\frac{\log(L_{j+1}/L_{j-1})}{\lambda_j+\lambda_{j+1}},
```

a value strictly between $`\delta_{j+1}`$ and $`\delta_j`$. So the limits $`n\to\infty`$ and $`p_j-p_{j+1}\to0`$ cannot be exchanged, and for nearly equal fares the widths $`\delta_j`$ and $`\delta_{j+1}`$ appear only for large $`n`$. In numerical runs the delay grows about like $`\log(1/\text{gap})`$.

*Example.* Take rates $`1,2,2`$ and prices $`4,\ 2+10^{-12},\ 2`$. Both widths at $`n=50`$ are $`0.4027`$, next to $`\log(5)/4=0.4024`$, the merged value. At $`n=1000`$ they are within $`0.0017`$ of $`\delta_2=0.5493`$ and $`\delta_3=0.2554`$.

## Setting

Let $`D_n=V_n-V_{n-1}`$ and $`D_0:=p_1`$. As in Section 1 of proof.md (same argument, with Lipschitz constant $`L_k`$ and slope at least $`\lambda_1`$ below $`p_1`$): $`0<D_n<p_1`$ for $`n\ge1`$, $`t>0`$; $`D_n`$ increases strictly in $`t`$; and $`D_n<D_{n-1}`$. Its limit for $`t\to\infty`$ is $`p_1`$. Indeed $`D_n`$ increases to a limit $`m_n\le p_1`$ with $`G(m_n)=G(m_{n-1})=\dots=G(p_1)=0`$, where $`G(D)=\sum_i\lambda_i(p_i-D)^+`$ is strictly decreasing on $`[0,p_1]`$.

So $`T^j_n`$ is well defined, increases with $`n`$, and $`T^{j+1}_n<T^j_n`$ for $`n\ge1`$. Put $`T^{k+1}_n=0`$ for $`n\ge0`$, $`T^j_0=0`$ for $`j\le k`$, and $`T^1_n=+\infty`$ for $`n\ge1`$.

Fix $`j`$. Write $`u_n=p_j-D_n`$ and

```math
F(u)=\sum_i\lambda_i\bigl[(u+p_i-p_j)^+-(p_i-p_j)^+\bigr],\qquad \phi(u)=L_{j-1}u+\lambda_ju^+ .
```

Then $`u_n'=F(u_{n-1})-F(u_n)`$ for $`n\ge1`$. Name the price gaps

```math
\gamma_+=p_j-p_{j+1}\ (p_{k+1}:=0),\qquad \gamma_-=p_{j-1}-p_j,\qquad d=p_1-p_j .
```

So $`u_0=-d`$ and $`u_n\ge-d`$. The function $`F`$ is convex and increasing, and

```math
F=\phi\ \text{ on } [-\gamma_-,\gamma_+],\qquad F\ge\phi\ \text{ everywhere}.\qquad\text{(E1)}
```

Also, for $`n\ge1`$, $`u_n(t)\le\gamma_+`$ if and only if $`t\ge T^{j+1}_n`$, and $`u_n(t)\ge-\gamma_-`$ if and only if $`t\le T^{j-1}_n`$.

Now let $`a=a_j=1/\delta_j`$, $`x=L_{j-1}/a`$, $`y=L_j/a`$, $`\rho=xe^{1-x}=ye^{1-y}`$, and let $`g^\pm_n,P,H,E_n,D^k_n,\pi_k`$ be as in Section 2 of proof.md with $`\lambda_1,L,\lambda_2`$ replaced by $`L_{j-1},L_j,\lambda_j`$. ($`D^k_n`$ with two indices is the Poisson difference of that section, not $`D_n`$.) Since $`a_i`$ is the logarithmic mean of $`L_{i-1}`$ and $`L_i`$,

```math
a_{j-1}<L_{j-1}<a_j<L_j<a_{j+1},
```

where $`a_{j-1}`$ occurs only for $`j\ge3`$ and $`a_{j+1}`$ only for $`j\le k-1`$. Below, $`l`$ and $`l'`$ are integers.

**Lemma E1.** Let $`0\le\chi<1`$. The following infima are positive (in sums over $`k\ge0`$, and in $`D^k_n`$ and $`\pi_k`$, the letter $`k`$ is an index, not the number of fares):

```math
\sigma(\chi)=\inf\Bigl\{\sum_{i\ge1}\frac{\nu-s}{s+i}\,p_{\nu+i}(y(s+i)):\ \nu\ge1\text{ integer},\ 0\le s,\ ys\le\chi\nu\Bigr\},
```

```math
\sigma'(\chi)=\inf\Bigl\{\sum_{k\ge0}\frac{\mu-n}{\mu+k}\,p_{n+k}(x(\mu+k)):\ \mu\ge1\text{ real},\ n\ge0\text{ integer},\ n\le\chi x\mu\Bigr\}.
```

*Proof.* All terms are positive, since $`s<\nu`$ and $`n<\mu`$. So on bounded sets of $`\nu`$ (or $`\mu`$) the infimum of a positive continuous function over a compact set, for finitely many integers, is positive. For $`\nu`$ large take $`i`$ within $`\sqrt\nu`$ of $`(\nu-ys)/(y-1)\ge c\nu`$. The mean $`y(s+i)`$ differs from $`\nu+i`$ by $`O(\sqrt\nu)`$ and both have order $`\nu`$, so the weights are at least $`c\nu^{-1/2}`$, and $`(\nu-s)/(s+i)\ge c`$. There are about $`2\sqrt\nu`$ such $`i`$. The second sum is the same with $`k`$ near $`(x\mu-n)/(1-x)\ge c\mu`$. ∎

## Upper bound

*Claim: $`T^j_n\le\delta_j(n+l)`$ for some $`l`$, by downward induction on $`j`$.*

Assume $`T^{j+1}_n\le(n+l')/a_{j+1}`$ for all $`n`$ (for $`j=k`$: $`T^{k+1}=0`$). Let $`\chi=L_j/a_{j+1}<1`$ ($`\chi=0`$ if $`j=k`$) and $`\sigma=\sigma(\chi)`$, and take $`l\ge l'`$ with

```math
\sqrt{2\pi l}\ \ge\ \frac{\gamma_+}{\gamma_-}\cdot\frac{L_j}{L_{j-1}}\cdot\frac{\rho}{\sigma(1-\rho)} .
```

Define $`\overline u_n`$ as in Proposition 2.4 with $`C_1=\gamma_+e^{(y-1)l}/\sigma`$ and $`C_2=\gamma_-\sqrt{2\pi l}\,x^l`$. Part (a) of Proposition 2.4 applies unchanged: $`\overline u_n'\ge\phi(\overline u_{n-1})-\phi(\overline u_n)`$.

(A) *$`\overline u_n\ge\gamma_+`$ at $`t=T^{j+1}_n`$, $`n\ge1`$.* From $`p_M(ym)=e^{-(y-1)m}y^Mp_M(m)`$, for $`at\le n+l`$:

```math
\overline u_n(t)=C_1e^{-(y-1)l}\sum_{i\ge1}\frac{n+l-at}{at+i}\,p_{n+l+i}(y(at+i)).
```

With $`\nu=n+l`$ and $`s=aT^{j+1}_n`$ we have $`ys=L_jT^{j+1}_n\le L_j(n+l')/a_{j+1}\le\chi\nu`$, so (A) follows.

(B) *$`\overline u_n\ge-\gamma_-`$ for all $`n`$ and $`t\ge0`$.* Where $`\overline u_n<0`$: $`g^-_n(t)p_{n+l}(at)=x^{-l}p_{n+l}(xat)\le x^{-l}(2\pi l)^{-1/2}`$.

*Comparison.* We claim $`\overline u_n\ge u_n`$ for $`t\ge T^{j+1}_n`$, by induction on $`n`$. For $`n=0`$ this is (B), since $`u_0=-d\le-\gamma_-`$. For $`t\ge T^{j-1}_n`$ it follows from (B). On $`[T^{j+1}_n,T^{j-1}_n]`$ we have $`F(u_n)=\phi(u_n)`$. There $`w=\overline u_n-u_n`$ satisfies $`w\ge0`$ at the left end by (A), and, with some $`c(t)\in[L_{j-1},L_j]`$ as in the proof of (CP),

```math
w'\ge[\phi(\overline u_{n-1})-F(u_{n-1})]-c(t)w .
```

The bracket is $`\ge0`$. Indeed $`t\ge T^{j+1}_{n-1}`$, so $`u_{n-1}\le\gamma_+`$.

- If $`u_{n-1}\ge-\gamma_-`$, then $`F(u_{n-1})=\phi(u_{n-1})\le\phi(\overline u_{n-1})`$ by induction.
- If $`u_{n-1}<-\gamma_-`$, then $`F(u_{n-1})\le F(-\gamma_-)=\phi(-\gamma_-)\le\phi(\overline u_{n-1})`$ by (B).

So $`w\ge0`$. Hence $`u_n\le0`$ at $`t=\delta_j(n+l)`$, which is $`\ge T^{j+1}_n`$.

## Lower bound

*Claim: $`T^j_n\ge\delta_j(n-l)`$ for some $`l`$, by upward induction on $`j`$.*

Assume $`T^{j-1}_n\ge(n-l')/a_{j-1}`$ for all $`n`$ (nothing is needed if $`j=2`$). Let $`\chi'=\max(a_{j-1}/L_{j-1},1/2)<1`$ (for $`j=2`$: $`1/2`$) and $`\sigma'=\sigma'(\chi')`$. Here $`\sigma'\le1`$, because $`n=0`$ gives the value $`1`$ by Lemma 2.2. Take $`l\ge2l'/x`$ (no such condition if $`j=2`$) with

```math
\sqrt{2\pi l}\ \ge\ \frac d{\gamma_+}\cdot\frac y{\sigma'(1-\rho)} .
```

Define $`\underline u_n`$ as in Proposition 2.5 with $`C_1=d\,e^{(1-x)l}/\sigma'`$ and $`C_2=\gamma_+\sqrt{2\pi l}\,e^{-(y-1)l}/y`$. Part (a) applies unchanged: $`\underline u_n'\le\phi(\underline u_{n-1})-\phi(\underline u_n)`$.

(A') *$`\underline u_n\le\gamma_+`$ for all $`n\ge1`$, $`t\ge0`$.* Where $`\underline u_n>0`$ we have $`n-1\ge l`$ and

```math
\underline u_n\le C_2\,g^+_n\,p_{n-1}(at+l)=C_2\,y\,e^{(y-1)l}p_{n-1}(L_jt+yl)\le\gamma_+ .
```

(B') *$`\underline u_n(t)\le-d`$ if $`n=0`$ or $`t\ge T^{j-1}_n`$.* From $`p_M(xm)=e^{(1-x)m}x^Mp_M(m)`$, for $`at+l\ge n`$:

```math
\underline u_n(t)=-C_1e^{-(1-x)l}\sum_{k\ge0}\frac{at+l-n}{at+l+k}\,p_{n+k}(x(at+l+k)).
```

With $`\mu=at+l`$: $`n\le a_{j-1}t+l'\le\chi'(L_{j-1}t+xl)=\chi'x\mu`$, so the sum is at least $`\sigma'`$ (and $`at+l>n`$). For $`n=0`$ the condition is trivial, and the sum is $`1`$ by Lemma 2.2.

*Comparison.* We claim $`\underline u_n\le u_n`$ for $`t\ge T^{j+1}_n`$, by induction on $`n`$. For $`n=0`$ this is (B'). For $`t\ge T^{j-1}_n`$ it follows from (B') and $`u_n\ge-d`$. On $`[T^{j+1}_n,T^{j-1}_n]`$ the function $`w=u_n-\underline u_n`$ is $`\ge0`$ at the left end by (A') (for $`j=k`$: $`u_n(0)=p_k=\gamma_+`$), $`F(u_n)=\phi(u_n)`$, and

```math
w'\ge[F(u_{n-1})-\phi(\underline u_{n-1})]-c(t)w .
```

The bracket is at least $`\phi(u_{n-1})-\phi(\underline u_{n-1})\ge0`$ by (E1) and the induction, as $`t\ge T^{j+1}_{n-1}`$. So $`w\ge0`$, and $`u_n>0`$ for $`T^{j+1}_n\le t<\delta_j(n-l)`$, and trivially before $`T^{j+1}_n`$.

The two inductions do not depend on each other. This proves (i). Fix one $`l`$ good for both bounds.

## Step widths

The bounds $`\underline u_n\le u_n\le\overline u_n`$ hold for $`t\ge T^{j+1}_n`$. So Corollary 2.6 holds, with the same proof, for all $`(n,t)`$ with $`t\ge T^{j+1}_n`$ and $`at\ge1`$. (For the parts with $`|\zeta|\le\sqrt{at}`$ take $`at`$ large; by (i) and $`a_{j+1}>a_j`$ such points satisfy $`t\ge T^{j+1}_n`$.)

Fix $`(m,t)`$ in a compact set, $`m`$ an integer. By (i) and $`a_{j-1}<a_j<a_{j+1}`$, for $`N`$ large

```math
T^{j+1}_{N+m}<\delta_jN+t<T^{j-1}_{N+m-1},
```

so $`u_{N+m}`$ and $`u_{N+m-1}`$ lie in $`[-\gamma_-,\gamma_+]`$ there and solve the equation with $`\phi`$. So Lemma 3.1 (iii) holds for $`U^N_m(t)=N^{3/2}\rho^{-N}u_{N+m}(\delta_jN+t)`$, with limits in the class $`\mathcal S`$ of Section 3 for the rates $`(L_{j-1},\lambda_j)`$. Lemma 3.1 (i), (ii), Lemma 4.2, Proposition 5.1 and Lemma 5.2 are statements about $`\mathcal S`$ only, and the proof of Theorem 1 (ii) then gives (ii). ∎

## Not claimed

Convergence of $`T^j_n-\delta_jn`$ for $`k\ge3`$ is not claimed. The identities (6.3) get extra terms at the neighbouring thresholds. These should be exponentially small, but this was not written out.

## Numbers

These are tests, not proofs. "Referee 1", "referee 2" and "referee 3" are the AI referee who wrote this file, the second reader, and the reader on our other machine.

| check | result | program |
|---|---|---|
| four instances with $`k=3`$ or $`4`$ fares, $`n\le200`$ | width errors shrink; the largest at $`n=200`$ is $`6.4\cdot10^{-3}`$ (rates 1/2, 1, 3/10, 2; prices 10, 5, 4, 1; fare 3) | referee 1, long double; referees 2 and 3, own exact programs, for the value $`6.4\cdot10^{-3}`$ |
| the same fare at $`n=2000`$ | $`3.8\cdot10^{-4}`$ | referees 1 and 2 |
| eight instances with three to five fares, nearly equal ones included | agreement with $`\delta_j`$ for large $`n`$ | referee 2, 704-bit |
| rates 1, 2, 2, prices $`4,\ 2+10^{-12},\ 2`$, at $`n=50`$ | both widths are still at the merged value $`\log(5)/4`$, not at $`\delta_2,\delta_3`$ | referee 2; also the solver of referee 3, called by `checks/statement.py` |
| explicit bounds, two instances with three and four fares | no violation at about 171,000 grid points; $`\sigma,\sigma'`$ from a scan, not proved | referee 2 |
| explicit bounds, rates 1, 6, 30, prices 3, 2, 1, fares 2 and 3 | no violation at 1072 sampled points | referee 3 |

The approach is slow when $`\lambda_j`$ is small against $`L_{j-1}`$, because $`\rho`$ is then near $`1`$. In the instance named in the first row of the table (rates 1/2, 1, 3/10, 2; prices 10, 5, 4, 1) the long double values of referee 1 for fare 2 beyond $`n=300`$ and fare 4 beyond $`n=500`$ were wrong, because $`\rho^n`$ drops below the rounding level; they were discarded. Referee 3 did not check the values for $`n=2000`$.
