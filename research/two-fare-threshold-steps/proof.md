# Proof: slope, step widths and offset of the two-fare threshold

*AI-generated, read line by line by two AI referees in separate sessions, no human review. There is no Lean formalisation.*

## 0. Setting and results

The rates are $`\lambda_1,\lambda_2>0`$ and the fares are $`p_1>p_2>0`$. Write $`L=\lambda_1+\lambda_2`$, $`d=p_1-p_2`$, $`q=p_2`$, $`z^+=\max(z,0)`$, and

```math
\phi(u)=\lambda_1u+\lambda_2u^+,\qquad a=\frac{\lambda_2}{\log(L/\lambda_1)},\qquad \delta=\frac1a=\frac{\log(1+\lambda_2/\lambda_1)}{\lambda_2},\qquad x=\frac{\lambda_1}{a},\qquad y=\frac La .
```

The function $`\phi`$ is increasing. It has slope $`\lambda_1`$ for $`u<0`$ and slope $`L`$ for $`u>0`$, and $`\phi(cu)=c\,\phi(u)`$ for $`c\ge0`$.

The number $`a`$ is the logarithmic mean of $`\lambda_1`$ and $`L`$, so $`x<1<y`$. Also $`y-x=\lambda_2\delta=\log(y/x)`$, hence

```math
\rho:=x\,e^{1-x}=y\,e^{1-y}\in(0,1).\qquad\text{(0.1)}
```

Write $`p_k(\mu)=e^{-\mu}\mu^k/k!`$ for $`k\ge0`$ and $`p_k=0`$ for $`k<0`$. "Mean" always refers to the argument $`\mu`$. (The Poisson weights $`p_k(\mu)`$ always carry an argument; the fares $`p_1,p_2`$ never do.) As functions of $`t`$, the $`p_k(at+\mathrm{const})`$ solve $`f_k'=a(f_{k-1}-f_k)`$. We use

```math
p_{M-1}(\mu)-p_M(\mu)=\frac{M-\mu}{\mu}\,p_M(\mu)\qquad(\mu>0,\ M\ge0),\qquad\text{(0.2)}
```

```math
\max_\mu p_k(\mu)=e^{-k}\frac{k^k}{k!}\le(2\pi k)^{-1/2}\quad(k\ge1),\qquad \max_k p_k(\mu)\le\mu^{-1/2}.\qquad\text{(0.3)}
```

The second part of (0.3) is trivial for $`\mu<1`$. For $`\mu\ge1`$ the maximum is at $`K=\lfloor\mu\rfloor\ge\mu/2`$ and is at most $`(2\pi K)^{-1/2}\le(\pi\mu)^{-1/2}`$.

$`T_n`$ ($`n\ge1`$) is the time to go up to which a low fare is accepted when $`n`$ units are left; $`T_0=0`$. It exists by Section 1. The threshold is $`\theta(t)=\#\{n\ge1:T_n<t\}`$: with time $`t`$ to go the low fare is accepted if and only if $`n>\theta(t)`$. The step widths of $`\theta`$ are the $`T_{n+1}-T_n`$.

**Theorem 1.** For all $`\lambda_1,\lambda_2>0`$ and $`p_1>p_2>0`$:

- (i) $`|T_n-\delta n|\le C`$ for all $`n`$. The constant $`C`$ is given by Propositions 2.4 and 2.5, explicitly except for the positive constant $`\sigma_0`$ of Lemma 2.3, and depends only on $`\lambda_1,\lambda_2,d/q`$. So $`\theta(t)=at+O(1)`$; in particular $`\theta(t)/t\to a`$.
- (ii) $`T_{n+1}-T_n\to\delta=\log(1+\lambda_2/\lambda_1)/\lambda_2`$.

The limits do not depend on $`p_1,p_2`$.

**Theorem 2.** $`T_n-\delta n`$ converges to a finite $`x_\infty`$, and

```math
x_\infty=\frac1{\lambda_2}\log\frac{\lambda_2\,L\,Q_+}{2a(L-a)\,Q_-},
```

where $`Q_+,Q_->0`$ are the limits of the moments $`Q_+(t),Q_-(t)`$ of Section 6.

**Theorem 3.** $`x_\infty`$ depends on the prices only through $`r=d/q=p_1/p_2-1`$, and $`r\mapsto x_\infty(r)`$ is continuous, strictly decreasing, and maps $`(0,\infty)`$ onto $`\mathbb R`$.

So the slope is price-free, but the offset is not: every real offset occurs for exactly one price ratio.

## 1. The dynamic programme

Let $`V_n(t)`$ be the greatest expected revenue with $`n`$ units and time $`t`$ to go. The arrival rates are bounded and there are two actions per arrival, so $`V`$ is the unique solution of

```math
V_n'=\lambda_1(p_1-V_n+V_{n-1})^++\lambda_2(p_2-V_n+V_{n-1})^+\quad(n\ge1),\qquad V_n(0)=0,\quad V_0=0.
```

(For any non-anticipating policy, revenue so far plus $`V_{\text{units left}}(\text{time left})`$ is a supermartingale. It is a martingale if an offer $`p`$ is accepted exactly when $`p\ge V_n-V_{n-1}`$.)

Put $`u_n=p_2-(V_n-V_{n-1})`$ for $`n\ge1`$ and $`u_0=-d`$. Then $`u_n(0)=q`$. With $`\psi(u)=\lambda_1(u+d)^++\lambda_2u^+`$ we have $`\psi(u_0)=0`$, $`V_n'=\psi(u_n)`$ and $`u_n'=\psi(u_{n-1})-\psi(u_n)`$.

*$`u_n>-d`$ for $`n\ge1`$.* The function $`w=u_n+d`$ has $`w(0)=p_1>0`$. As long as $`w\ge0`$, $`\psi(u_n)\le Lw`$, so $`w'\ge-Lw`$ and $`w(t)\ge p_1e^{-Lt}>0`$. So the high fare is always accepted, $`\psi(u)=\lambda_1d+\phi(u)`$ at all values taken, and

```math
u_n'=\phi(u_{n-1})-\phi(u_n)\quad(n\ge1),\qquad u_n(0)=q\quad(n\ge1),\qquad u_0=-d.\qquad\text{(1.1)}
```

*$`u_n'<0`$ for $`t>0`$, and $`u_{n-1}<u_n`$.* For $`n=1`$: $`u_1'=\phi(-d)-\phi(u_1)<0`$. Let $`n\ge2`$ and assume $`u_{n-1}'<0`$ on $`(0,\infty)`$. The function $`v=u_n'`$ is locally Lipschitz, $`v(0)=\phi(q)-\phi(q)=0`$, and for almost every $`t`$ we have $`v'=-c(t)v+g(t)`$ with $`c\in[\lambda_1,L]`$ and $`g=(\phi(u_{n-1}))'\le\lambda_1u_{n-1}'<0`$. Hence $`v<0`$ for $`t>0`$. So for all $`n\ge1`$ and $`t>0`$: $`\phi(u_{n-1})<\phi(u_n)`$, that is $`u_{n-1}<u_n`$. Thus $`V_n`$ is concave in $`n`$.

*Limit.* $`u_n`$ decreases to a limit $`l_n\ge-d`$, and $`u_n'\to\phi(l_{n-1})-\phi(l_n)`$, which must be $`0`$. So $`l_n=l_{n-1}=\dots=-d`$.

So $`u_n`$ decreases strictly from $`q>0`$ towards $`-d<0`$ and has exactly one zero $`T_n>0`$; and $`u_n<u_{n+1}`$ gives $`T_n<T_{n+1}`$. The low fare is accepted with $`n`$ units if and only if $`u_n(t)\ge0`$, that is $`t\le T_n`$. So $`\theta`$ is well defined.

**Comparison principle (CP).** Let $`v_n`$, $`n\ge0`$, be continuous on $`[0,\infty)`$ and $`C^1`$ off a locally finite set, with $`v_0\ge-d`$, and with $`v_n(0)\ge q`$ and $`v_n'\ge\phi(v_{n-1})-\phi(v_n)`$ for $`n\ge1`$. Then $`v_n\ge u_n`$ for all $`n`$. The same holds with all inequalities reversed.

*Proof.* Induction on $`n`$. The function $`w=v_n-u_n`$ satisfies $`w'\ge[\phi(v_{n-1})-\phi(u_{n-1})]-c(t)w\ge-c(t)w`$ with $`\lambda_1\le c\le L`$, and $`w(0)\ge0`$. ∎ (The same proof compares two solutions with other boundary or initial data.)

## 2. Gauge, explicit super- and subsolutions, the slope

**Gauge.** Let $`g^+_n(t)=y^ne^{-(y-1)at}`$ and $`g^-_n(t)=x^ne^{(1-x)at}`$. Write $`u_n=g^+_nP_n`$ where $`u_n\ge0`$ and $`u_n=-g^-_nH_n`$ where $`u_n\le0`$; so $`P,H\ge0`$. Let

```math
E_n(t)=\frac{g^-_n(t)}{g^+_n(t)}=e^{\lambda_2(t-\delta n)} .
```

A direct computation from (1.1), using $`ya=L`$ and $`xa=\lambda_1`$, gives

```math
u_{n-1},u_n\ge0:\qquad P_n'=a(P_{n-1}-P_n),\qquad\text{(2.1)}
```

```math
u_{n-1},u_n\le0:\qquad H_n'=a(H_{n-1}-H_n),\qquad\text{(2.2)}
```

```math
u_{n-1}\le0\le u_n:\qquad P_n'=-a(P_n+E_nH_{n-1}),\qquad\text{(2.3)}
```

and $`H_0=d\,e^{-(1-x)at}`$, $`P_n(0)=q\,y^{-n}`$. By (0.1),

```math
g^\pm_{n+1}(t+\delta)=\rho\,g^\pm_n(t).\qquad\text{(2.4)}
```

**Lemma 2.1.** For $`b\in[0,1]`$ and $`j\ge1`$ let $`\pi_j(b)=p_j(j+b)-p_{j-1}(j+b)=b(j+b)^{j-1}e^{-j-b}/j!`$. Then $`0\le\pi_{j+1}(b)\le\pi_j(b)`$.

*Proof.* $`\pi_{j+1}/\pi_j=\frac{j+b}{j+1}\bigl(1+\frac1{j+b}\bigr)^j/e\le1`$. ∎

**Lemma 2.2.** For $`w\ge0`$ and integers $`k\ge0`$ put $`\pi_k(w)=p_k(k+w)-p_{k-1}(k+w)`$, which equals $`w(w+k)^{k-1}e^{-w-k}/k!`$ for $`w>0`$. Then $`\sum_{k\ge0}\rho^k\pi_k(w)=e^{-(1-x)w}`$.

*Proof.* By $`\rho=xe^{1-x}`$ the left side is $`e^{-(1-x)w}`$ times $`\sum_k(xw)(xw+kx)^{k-1}e^{-xw-kx}/k!`$. This sum is the total mass of the generalised Poisson (Borel-Tanner) law with parameters $`xw`$ and $`x<1`$, which is $`1`$. (For $`w=0`$ only $`k=0`$ contributes.) ∎

**Lemma 2.3.** For $`m\ge1`$ let $`S_m=\sum_{i\ge1}\frac mi\,p_{m+i}(yi)`$. Then $`\sigma_0:=\inf_mS_m>0`$.

*Proof.* Each $`S_m>0`$. For large $`m`$ and $`|i-m/(y-1)|\le\sqrt m`$ we have $`yi-(m+i)=O(\sqrt m)`$ and both numbers are of order $`m`$. So $`p_{m+i}(yi)\ge c\,m^{-1/2}`$ by Stirling's formula, and $`m/i\ge c`$. Summing about $`2\sqrt m`$ terms, $`S_m\ge c'>0`$. ∎

**Proposition 2.4 (upper bound).** If $`l\ge1`$ is an integer with

```math
\sqrt{2\pi l}\ \ge\ \frac qd\cdot\frac L{\lambda_1}\cdot\frac{\rho}{\sigma_0(1-\rho)},\qquad\text{(2.5)}
```

then $`T_n\le\delta(n+l)`$ for all $`n\ge1`$.

*Proof.* For $`k\ge l`$ let $`D^k_n(t)=p_{n+k-1}(at+k-l)-p_{n+k}(at+k-l)`$. By (0.2), wherever its mean $`at+k-l`$ is positive, it is positive for $`at<n+l`$, zero at $`at=n+l`$ and negative after; and $`(D^k_n)'=a(D^k_{n-1}-D^k_n)`$. Put

```math
C_1=\frac{q\,e^{(y-1)l}}{\sigma_0},\qquad C_2=d\sqrt{2\pi l}\;x^l,\qquad \overline P_n=C_1\sum_{k\ge l+1}\rho^kD^k_n,\qquad \overline H_n=-C_2D^l_n,
```

```math
\overline u_n=g^+_n\overline P_n\ \text{ for } at\le n+l,\qquad \overline u_n=-g^-_n\overline H_n\ \text{ for } at\ge n+l .
```

The series converges uniformly with its derivatives. The function $`\overline u_n`$ is continuous (both forms vanish at $`at=n+l`$), and it is $`\ge0`$ before and $`\le0`$ after. We check the hypotheses of (CP).

(a) *Equation, $`n\ge1`$.* If $`at<n-1+l`$ or $`at>n+l`$, then $`\overline u_{n-1}`$ and $`\overline u_n`$ have the same sign and (2.1), (2.2) hold with equality. In the cell $`at=n-1+l+b`$, $`0<b<1`$, we have $`\overline u_{n-1}\le0\le\overline u_n`$ and need $`\overline P_n'\ge-a(\overline P_n+E_n\overline H_{n-1})`$. As $`\overline P_n'=a(\overline P_{n-1}-\overline P_n)`$, this is $`-\overline P_{n-1}\le E_n\overline H_{n-1}`$. With $`j=n-1+k`$ the mean $`at+k-l`$ equals $`j+b`$, so $`-D^k_{n-1}=\pi_{n-1+k}(b)`$, and by Lemma 2.1 (note $`n-1+l\ge1`$)

```math
-\overline P_{n-1}\le C_1\,\pi_{n-1+l}(b)\,\frac{\rho^{l+1}}{1-\rho},\qquad \overline H_{n-1}=C_2\,\pi_{n-1+l}(b).
```

In the cell $`E_n\ge e^{\lambda_2\delta(l-1)}=e^{(y-x)l}\lambda_1/L`$. So it is enough that $`C_1\rho^{l+1}/(1-\rho)\le C_2e^{(y-x)l}\lambda_1/L`$. Insert $`C_1`$, $`C_2`$ and $`x^l=\rho^le^{-(1-x)l}`$. The exponentials cancel, since $`y-1=-(1-x)+(y-x)`$, and what remains is (2.5).

(b) *Initial values.* Let $`m=n+l`$ and $`k=l+i`$, $`i\ge1`$. By (0.2), $`D^k_n(0)=\frac mi\,p_{m+i}(i)`$, and $`y^n\rho^{l+i}p_{m+i}(i)=y^{-l}\rho^lp_{m+i}(yi)=e^{-(y-1)l}p_{m+i}(yi)`$. So $`\overline u_n(0)=C_1e^{-(y-1)l}S_m\ge q`$.

(c) *Boundary.* $`\overline u_0\ge0`$ for $`at\le l`$. For $`\mu=at>l`$ we have $`\overline H_0\le C_2p_l(\mu)`$ and $`g^-_0\,p_l(\mu)=e^{-x\mu}\mu^l/l!=x^{-l}p_l(x\mu)\le x^{-l}(2\pi l)^{-1/2}`$. So $`\overline u_0\ge-C_2x^{-l}(2\pi l)^{-1/2}=-d`$.

By (CP) $`\overline u_n\ge u_n`$, so $`u_n\le0`$ at $`t=\delta(n+l)`$. ∎

**Proposition 2.5 (lower bound).** If $`l\ge1`$ is an integer with

```math
\sqrt{2\pi l}\ \ge\ \frac dq\cdot\frac y{1-\rho},\qquad\text{(2.6)}
```

then $`T_n\ge\delta(n-l)`$ for all $`n\ge1`$.

*Proof.* Now let $`D^k_n(t)=p_{n+k-1}(at+k+l)-p_{n+k}(at+k+l)`$, $`k\ge0`$. It is positive, zero or negative according as $`at+l`$ is less than, equal to or greater than $`n`$. Put

```math
C_1=d\,e^{(1-x)l},\qquad C_2=\frac{q\sqrt{2\pi l}\;e^{-(y-1)l}}y,\qquad \underline P_n=C_2D^0_n,\qquad \underline H_n=-C_1\sum_{k\ge0}\rho^kD^k_n,
```

```math
\underline u_n=g^+_n\underline P_n\ \text{ for } at\le n-l,\qquad \underline u_n=-g^-_n\underline H_n\ \text{ for } at\ge n-l\qquad(t\ge0).
```

(a) *Equation, $`n\ge1`$.* As before we need, in the cell $`at=n-1-l+b`$, $`0<b<1`$, $`t\ge0`$ (so $`n-1\ge l\ge1`$), the inequality $`-\underline P_{n-1}\ge E_n\underline H_{n-1}`$. That is $`C_2\pi_{n-1}(b)\ge E_nC_1\sum_k\rho^k\pi_{n-1+k}(b)`$. By Lemma 2.1 and $`E_n\le e^{-(y-x)l}`$ it is enough that $`C_2\ge e^{-(y-x)l}C_1/(1-\rho)`$, which is (2.6).

(b) *Boundary.* $`\underline u_0=-g^-_0\underline H_0`$ for all $`t\ge0`$, and by Lemma 2.2 with $`w=at+l`$, $`g^-_0\underline H_0=C_1e^{(1-x)at}e^{-(1-x)(at+l)}=d`$. So $`\underline u_0=-d`$.

(c) *Initial values.* For $`n\le l`$, $`\underline u_n(0)\le0`$. For $`n>l`$,

```math
\underline u_n(0)\le C_2y^np_{n-1}(l)=C_2\,y\,e^{(y-1)l}p_{n-1}(yl)\le C_2\,y\,e^{(y-1)l}(2\pi(n-1))^{-1/2}\le q,
```

as $`n-1\ge l`$.

By (CP) $`\underline u_n\le u_n`$, so $`u_n>0`$ for $`t<\delta(n-l)`$. ∎

Theorem 1 (i) follows: $`|T_n-\delta n|\le\delta l`$ if $`l`$ satisfies (2.5) and (2.6), and then $`|\theta(t)-at|\le l+1`$. **From now on $`l`$ is a fixed integer satisfying both**, so both propositions and both explicit functions are available with the same $`l`$.

**Corollary 2.6.** Write $`\zeta=n-at`$. There are $`C,c>0`$ (depending on $`\lambda_1,\lambda_2,d/q,l,q`$, locally uniformly in $`d,q`$) such that for $`at\ge1`$:

- if $`u_n(t)\ge0`$, then $`\zeta\ge-l`$ and $`P_n(t)\le C(\zeta+l)(at)^{-3/2}`$;
- if $`u_n(t)\le0`$, then $`\zeta\le l`$ and $`H_n(t)\le C(l-\zeta)(at)^{-3/2}`$;
- if $`l<\zeta\le\sqrt{at}`$, then $`u_n(t)>0`$ and $`P_n(t)\ge c(\zeta-l)(at)^{-3/2}`$;
- if $`-\sqrt{at}\le\zeta<-l`$, then $`u_n(t)<0`$ and $`H_n(t)\ge c(-\zeta-l)(at)^{-3/2}`$.

*Proof.* The sign statements are Propositions 2.4 and 2.5. Where $`u_n>0`$: $`0<u_n\le\overline u_n`$ gives $`P_n\le\overline P_n`$, and by (0.2) and (0.3)

```math
\overline P_n=C_1\sum_{i\ge1}\rho^{l+i}\,\frac{\zeta+l}{at+i}\,p_{n+l+i}(at+i)\le C(\zeta+l)(at)^{-3/2}.
```

Where $`u_n<0`$: $`\underline u_n\le u_n`$ gives $`H_n\le\underline H_n=C_1\sum_k\rho^k\frac{l-\zeta}{at+k+l}\,p_{n+k}(at+k+l)`$; use (0.3). For $`\zeta>l`$: $`P_n\ge\underline P_n=C_2\frac{\zeta-l}{at+l}\,p_n(at+l)`$, and $`p_n(at+l)\ge c(at)^{-1/2}`$ for $`|\zeta|\le\sqrt{at}`$ by Stirling. For $`\zeta<-l`$: $`H_n\ge\overline H_n=C_2\frac{-\zeta-l}{at}\,p_{n+l}(at)`$, likewise. (Bounded values of $`at`$ involve finitely many $`n`$, for which these Poisson weights have a positive minimum.) ∎

**Moment tail.** For $`at\ge1`$ and $`R\ge1`$,

```math
\sum_{n:\ \zeta>R\sqrt{at}}\zeta\,P_n(t)\;+\sum_{n:\ -\zeta>R\sqrt{at}}(-\zeta)\,H_n(t)\ \le\ C\,R^{-2}.\qquad\text{(2.7)}
```

Indeed, by the same formulas $`\zeta P_n\le C\sum_i\rho^i\frac{(\zeta+l)^2}{at+i}\,p_{n+l+i}(at+i)`$. With $`N`$ a Poisson variable of mean $`\mu=at+i`$ we have $`\zeta+l=N-\mu`$, and the sum of $`(N-\mu)^2p_N(\mu)/\mu`$ over $`N-\mu>R\sqrt{at}`$ is at most

```math
\frac{\mathbb E(N-\mu)^4}{\mu R^2at}=\frac{\mu+3\mu^2}{\mu R^2at}\le\frac{C(1+i)}{R^2}.
```

The same holds for $`H`$.

## 3. The limit class

**Definition.** $`\mathcal S`$ is the set of all $`U=(U_j(t))`$, $`j\in\mathbb Z`$, $`t\in\mathbb R`$, with $`U_j'=\phi(U_{j-1})-\phi(U_j)`$ and $`U_j(t)`$ nonincreasing in $`t`$, such that in the gauge of Section 2 ($`U_j=g^+_jP_j`$ where $`U_j\ge0`$, $`U_j=-g^-_jH_j`$ where $`U_j\le0`$), with $`\zeta=j-at`$ and the constants $`C,c`$ of Corollary 2.6:

- if $`U_j(t)\ge0`$, then $`\zeta\ge-l`$ and $`P_j(t)\le C(\zeta+l)`$;
- if $`\zeta>l`$, then $`U_j(t)>0`$ and $`P_j(t)\ge c(\zeta-l)`$;
- if $`U_j(t)\le0`$, then $`\zeta\le l`$ and $`H_j(t)\le C(l-\zeta)`$;
- if $`\zeta<-l`$, then $`U_j(t)<0`$ and $`H_j(t)\ge c(-\zeta-l)`$.

**Lemma 3.1.**

- (i) $`\mathcal S`$ is compact for locally uniform convergence.
- (ii) The shift $`(\Sigma_kU)_j(t):=\rho^{-k}U_{j+k}(t+\delta k)`$, $`k\in\mathbb Z`$, maps $`\mathcal S`$ to $`\mathcal S`$. In gauge form it is $`P\mapsto P_{j+k}(t+\delta k)`$, $`H\mapsto H_{j+k}(t+\delta k)`$.
- (iii) Every sequence of $`N`$'s tending to infinity has a subsequence along which

```math
U^N_j(t):=N^{3/2}\rho^{-N}u_{N+j}(\delta N+t)
```

converges locally uniformly to an element of $`\mathcal S`$, and $`N^{3/2}P_{N+j}(\delta N+t)`$, $`N^{3/2}H_{N+j}(\delta N+t)`$ converge to its $`P`$, $`H`$.

*Proof.* (ii) is (2.4) and the invariance of $`\zeta`$.

(iii) By (2.4), $`g^\pm_{N+j}(\delta N+t)=\rho^Ng^\pm_j(t)`$, so the $`P`$ and $`H`$ of $`U^N`$ are $`N^{3/2}P_{N+j}(\delta N+t)`$ and $`N^{3/2}H_{N+j}(\delta N+t)`$. Here $`a(\delta N+t)=N+at`$, so $`N^{3/2}(N+at)^{-3/2}\to1`$, and Corollary 2.6 gives the four bounds on compact sets, with constants tending to $`C,c`$, for $`N`$ large. So $`U^N`$ is locally bounded. By the equation it is locally equi-Lipschitz. Arzela-Ascoli and a diagonal sequence give a limit, which solves the integrated equation, so it is $`C^1`$ and solves the equation. The bounds and monotonicity pass to the limit. The implications starting from $`U\ge0`$ or $`U\le0`$ pass by continuity: if $`U_j(t)>0`$ the approximants are positive; if $`U_j(t)=0`$ the sign statements force $`|\zeta|\le l`$, and $`P=H=0`$.

(i) is the same argument. ∎

## 4. Slow variation far from the boundary

**Lemma 4.1.** If $`X`$ is Poisson with mean $`\mu`$ and $`Z`$ is an independent integer variable, the total variation distance of $`X`$ and $`X+Z`$ is at most $`\mathbb E|Z|\,\mu^{-1/2}`$.

*Proof.* For $`Z=1`$ the distance is $`\max_kp_k(\mu)`$ by unimodality; use (0.3), the triangle inequality and conditioning on $`Z`$. ∎

**Lemma 4.2.** For every $`B`$ there are $`Z_0,C'`$ (depending only on $`B`$ and the constants of $`\mathcal S`$) such that for all $`U\in\mathcal S`$, integers $`|h|\le B`$ and reals $`|s|\le B`$, with $`\zeta=j-at`$:

```math
\zeta\ge Z_0\ \Rightarrow\ \Bigl|\frac{P_{j+h}(t+s)}{P_j(t)}-1\Bigr|\le C'\zeta^{-1/4},\qquad
\zeta\le-Z_0\ \Rightarrow\ \Bigl|\frac{H_{j+h}(t+s)}{H_j(t)}-1\Bigr|\le C'|\zeta|^{-1/4}.
```

*Proof.* Take $`Z_0\ge2(l+1+B(1+a))`$, so that both starting points have $`\zeta`$-coordinate at least $`\zeta/2\ge l+1`$. Let $`N_r`$ be a Poisson process of rate $`a`$ and $`Y_r=(j-N_r,\,t-r)`$. Its $`\zeta`$-coordinate is $`\zeta-(N_r-ar)`$, a martingale with variance $`ar`$. Let $`\sigma`$ be the first $`r`$ with $`\zeta(Y_r)<l+1`$.

Before $`\sigma`$ we have $`\zeta(Y_r)\ge l+1`$, so $`U>0`$ at $`Y_r`$, and $`U\ge0`$ at its lower neighbour, where $`\zeta\ge l`$ (at $`\zeta=l`$ by continuity in $`t`$). So by (2.1) $`P(Y_{\min(r,\sigma)})`$ is a martingale ($`P`$ is bounded by a linear function of $`\zeta`$, so all expectations exist): $`P_j(t)=\mathbb E\,P(Y_{\min(r,\sigma)})`$. At $`\sigma`$, $`\zeta(Y)\ge l`$ because the jumps are $`-1`$, so $`P(Y_\sigma)\le C(2l+1)`$. Let $`F(k)=P_k(t-r)`$ if $`k-a(t-r)\ge l+1`$ and $`F(k)=0`$ otherwise. Then

```math
|P_j(t)-\mathbb E\,F(j-N_r)|\le C\,\mathbb P(\sigma\le r)+\mathbb E[F(j-N_r);\ \sigma\le r].
```

Take $`r=\zeta/a`$. Kolmogorov's inequality gives $`\mathbb P(\sigma\le r)\le ar/(\zeta-l-1)^2\le C/\zeta`$. By $`0\le F\le C(\zeta(Y_r)^++l)`$ and Cauchy-Schwarz the last term is at most $`C\zeta\cdot\zeta^{-1/2}`$. So $`P_j(t)=\mathbb E\,F(j-N_r)+O(\zeta^{1/2})`$.

The same holds for the start $`(j+h,t+s)`$ and running time $`r+s`$, which ends at the same absolute time $`t-r`$, with the same $`F`$. Say $`s\ge0`$ (else exchange the two starts). Then the two end positions are $`j-N_r`$ and $`j+h-N_r-N'_s`$ with $`N'`$ independent, so by Lemma 4.1 their laws differ by $`O(\zeta^{-1/2})`$ in total variation. Couple them optimally and use Cauchy-Schwarz:

```math
|\mathbb E\,F(j-N_r)-\mathbb E\,F(j+h-N_{r+s})|\le C\zeta\,(\zeta^{-1/2})^{1/2}=C\zeta^{3/4}.
```

As $`P_j(t)\ge c(\zeta-l)`$, the first claim follows.

For $`H`$ use (2.2) and stop when $`\zeta(Y_r)`$ reaches $`-l`$. The $`\zeta`$-coordinate moves upward continuously, so it equals $`-l`$ at the stopping time, and $`H\le2Cl`$ there. For $`\zeta(Y)\le-l`$ both $`U_j`$ and $`U_{j-1}`$ are $`\le0`$, so (2.2) applies. The rest is the same. ∎

## 5. Rigidity, and the step widths

**Proposition 5.1.** Every $`U\in\mathcal S`$ satisfies $`U_{j+1}(t+\delta)=\rho\,U_j(t)`$.

*Proof.* Let $`W=\Sigma_1U\in\mathcal S`$; we must show $`W=U`$. For $`V\in\mathcal S`$ and $`c\ge0`$ put

```math
(M_cV)_j(t)=K_cV_j(t-c),\qquad K_c=e^{(\alpha-\beta)c/2},\qquad \alpha=a-\lambda_1=(1-x)a,\quad \beta=L-a=(y-1)a,\quad \alpha+\beta=\lambda_2 .
```

$`M_cV`$ solves the equation, which is autonomous and has $`\phi`$ positively homogeneous. Since $`g^+_j(t-c)=e^{\beta c}g^+_j(t)`$ and $`g^-_j(t-c)=e^{-\alpha c}g^-_j(t)`$, the $`P`$- and $`H`$-functions of $`M_cV`$ are

```math
e^{\lambda_2c/2}P^V_j(t-c),\qquad e^{-\lambda_2c/2}H^V_j(t-c).\qquad\text{(5.1)}
```

$`M_c`$ commutes with $`\Sigma_k`$. The $`\zeta`$-coordinate of $`(j,t-c)`$ is $`\zeta+ac`$.

*Step 1: $`M_cW\ge U`$ for large $`c`$.* Let $`ac\ge2l+1`$, and let $`c_0`$ be the constant $`c`$ in the definition of $`\mathcal S`$. Points with $`M_cW\ge0\ge U`$ are fine.

- If $`U_j(t)>0`$, then $`\zeta\ge-l`$ and $`\zeta+ac>l`$. So $`M_cW>0`$, with $`P`$-function at least $`e^{\lambda_2c/2}c_0(\zeta+ac-l)\ge e^{\lambda_2c/2}c_0(\zeta+l)\ge C(\zeta+l)\ge P^U`$ if $`e^{\lambda_2c/2}\ge C/c_0`$.
- If $`M_cW<0`$, then $`\zeta+ac\le l`$, so $`\zeta<-l`$ and $`U<0`$. The $`H`$-function of $`M_cW`$ is at most $`e^{-\lambda_2c/2}C(l-\zeta-ac)\le c_0(-\zeta-l)\le H^U`$ under the same condition.

So $`M_cW\ge U`$.

*Step 2: $`c^*=0`$.* Let $`c^*`$ be the least $`c\ge0`$ such that $`M_{c'}W\ge U`$ for all $`c'\ge c`$. It exists by Step 1 and continuity. Suppose $`c^*>0`$. Then there are $`c_i\to c^*`$, $`c^*/2<c_i<c^*`$, and points with $`(M_{c_i}W)_{j_i}(t_i)<U_{j_i}(t_i)`$. Let $`\zeta_i=j_i-at_i`$.

The $`P`$-function of $`W`$ at $`(j,t-c)`$ is $`P^U_{j+1}(t-c+\delta)`$. So by (5.1) and Lemma 4.2, for $`\zeta\ge Z`$ the $`P`$-function of $`M_{c_i}W`$ divided by that of $`U`$ is at least $`e^{\lambda_2c^*/4}(1-C'\zeta^{-1/4})>1`$, and for $`\zeta\le-Z`$ the quotient of the $`H`$-functions is at most $`e^{-\lambda_2c^*/4}(1+C'|\zeta|^{-1/4})<1`$, with $`Z`$ independent of $`i`$. So $`|\zeta_i|\le Z`$.

Apply $`\Sigma_{j_i}`$. With $`U^i=\Sigma_{j_i}U\in\mathcal S`$, $`W^i=\Sigma_1U^i`$, $`t_i'=t_i-\delta j_i`$ and $`|at_i'|=|\zeta_i|\le Z`$ we have $`(M_{c_i}W^i)_0(t_i')<U^i_0(t_i')`$ and $`M_{c^*}W^i\ge U^i`$ everywhere. By compactness pass to a subsequence: $`U^i\to U'\in\mathcal S`$, $`W^i\to\Sigma_1U'`$, $`t_i'\to t^*`$. The function $`D=M_{c^*}\Sigma_1U'-U'`$ is $`\ge0`$ everywhere, and $`D_0(t^*)=0`$. But

```math
D_0'=\bigl[\phi((M_{c^*}\Sigma_1U')_{-1})-\phi(U'_{-1})\bigr]-\bigl[\phi((M_{c^*}\Sigma_1U')_0)-\phi(U'_0)\bigr]\ \ge\ -L\,D_0,
```

so $`e^{Lt}D_0`$ is nondecreasing, and $`D_0=0`$ on $`(-\infty,t^*]`$. As $`t\to-\infty`$ we have $`\zeta=-at\to+\infty`$, $`U'_0>0`$, and the quotient $`(M_{c^*}\Sigma_1U')_0/U'_0\to e^{\lambda_2c^*/2}>1`$ by (5.1) and Lemma 4.2. This is a contradiction. So $`c^*=0`$ and $`W=M_0W\ge U`$.

*Step 3.* The same argument with $`U`$ and $`W`$ exchanged (Lemma 4.2 bounds the inverse quotient too) gives $`U\ge W`$. ∎

**Lemma 5.2.** For $`U\in\mathcal S`$, $`U_0`$ has exactly one zero $`z`$, $`|z|\le\delta l`$, and $`U_j`$ has exactly the zero $`z+\delta j`$.

*Proof.* $`U_0`$ is continuous, nonincreasing, positive for $`t<-\delta l`$ and negative for $`t>\delta l`$, so its zero set is an interval $`[z_1,z_2]`$. If $`z_1<z_2`$, then $`U_0'=0`$ on $`(z_1,z_2)`$, so $`\phi(U_{-1})=\phi(U_0)=0`$ and $`U_{-1}=0`$ there. By Proposition 5.1 $`U_{-1}(t)=\rho^{-1}U_0(t+\delta)`$, so $`U_0=0`$ on $`(z_1+\delta,z_2+\delta)`$. Repeating, $`U_0`$ vanishes at arbitrarily large times, a contradiction. The last claim is Proposition 5.1. ∎

**Proof of Theorem 1 (ii).** It is enough that each sequence of $`N`$'s has a subsequence with $`T_{N+1}-T_N\to\delta`$. Take one from Lemma 3.1 (iii), with limit $`U`$. The number $`T_N-\delta N`$ is a zero of $`U^N_0`$ and $`T_{N+1}-\delta N`$ is a zero of $`U^N_1`$. Both are bounded by Theorem 1 (i), and by locally uniform convergence their limit points are zeros of $`U_0`$ and $`U_1`$. By Lemma 5.2 they converge to $`z`$ and $`z+\delta`$. ∎

## 6. The offset converges (Theorem 2)

### 6.1 The limit waves are explicit

Let $`U\in\mathcal S`$. By Proposition 5.1, $`P_j(t)=p(s)`$ and $`H_j(t)=h(s)`$ with $`s=t-\delta j=-\zeta/a`$. Here $`h`$ is defined for $`s\ge z`$ and $`p`$ for $`s\le z`$, $`h(z)=p(z)=0`$, and both have at most linear growth.

*Negative side.* (2.2) reads $`h'(s)=a(h(s+\delta)-h(s))`$, $`s\ge z`$. So $`h(s)-a\int_s^{s+\delta}h`$ is a constant, say $`-C_0`$, and $`k(s):=h(s)-2aC_0(s-z)`$ satisfies $`k(s)=\frac1\delta\int_s^{s+\delta}k`$. (Note $`a\delta=1`$, and the mean of $`v-z`$ over $`[s,s+\delta]`$ is $`s-z+\delta/2`$.)

Claim: $`k`$ is constant. We have $`k(s)=\mathbb E\,k(X_\tau)`$ for the walk $`X`$ from $`s`$ with independent steps uniform on $`[0,\delta]`$, where $`s_0\ge z`$ is fixed and $`\tau`$ is the first step at which $`X`$ exceeds $`s_0+3\delta`$ (this $`\tau`$ is not the one of Section 6.3). For starts $`s',s''\in[s_0,s_0+\delta]`$, the laws after two steps have triangular densities on $`[s',s'+2\delta]`$ and $`[s'',s''+2\delta]`$, whose common mass is at least $`1/4`$; from the common part continue identically. So the stopped laws share mass at least $`1/4`$ and live in $`[s_0+3\delta,s_0+4\delta]`$. Writing $`\mathrm{osc}(k;I)`$ for the oscillation of $`k`$ on $`I`$,

```math
\mathrm{osc}(k;[s_0,s_0+\delta])\le\tfrac34\,\mathrm{osc}(k;[s_0+3\delta,s_0+4\delta]).
```

Iterating $`n`$ times, $`\mathrm{osc}(k;[s_0,s_0+\delta])\le(3/4)^nC(1+s_0+n)\to0`$. As $`k(z)=0`$,

```math
h(s)=\kappa(s-z),\quad s\ge z,\qquad \kappa>0\ \text{(by the lower bound in }\mathcal S).\qquad\text{(6.1)}
```

*Positive side.* Put $`\psi(r)=p(z-r)`$, $`r\ge0`$ (this $`\psi`$ is not the one of Section 1). By (2.1), (2.3), $`E_j(t)=e^{\lambda_2s}`$ and (6.1), with $`\kappa'=\kappa e^{\lambda_2z}`$ and $`\psi(0)=0`$:

```math
\psi'(r)=a\psi(r)+a\kappa'e^{-\lambda_2r}(\delta-r)\quad(0<r<\delta),\qquad \psi'(r)=a(\psi(r)-\psi(r-\delta))\quad(r>\delta).
```

Integrating, for $`r\ge\delta`$: $`\psi(r)=a\int_{r-\delta}^r\psi+\kappa'D`$, where, using $`e^{-\lambda_2\delta}=\lambda_1/L`$,

```math
D=a\int_0^\delta(\delta-v)e^{-\lambda_2v}\,dv=\frac1{\lambda_2}\Bigl(1-\frac aL\Bigr).
```

So $`\psi(r)=\kappa'D\,\mathbb E(\nu)+O(1)`$, with $`\nu`$ the number of uniform $`[0,\delta]`$ steps needed to go from $`r`$ down into $`[0,\delta)`$. By Wald's identity $`\mathbb E(\nu)=2r/\delta+O(1)`$. Hence $`\psi(r)/r\to2aD\kappa'`$. In terms of $`\zeta=-as`$, put $`A_+=\lim_{\zeta\to\infty}P/\zeta`$ and $`A_-=\lim_{\zeta\to-\infty}H/(-\zeta)`$. Then $`A_-=\kappa/a`$, $`A_+=2aD\kappa'/a`$, and

```math
\frac{A_+}{A_-}=2aD\,e^{\lambda_2z},\qquad 2aD=\frac{2a(L-a)}{\lambda_2L}.\qquad\text{(6.2)}
```

### 6.2 The moments

For the solution $`u`$ of the dynamic programme let

```math
Q_+(t)=\sum_{n\ge0:\ u_n(t)>0}(n-at)P_n(t),\qquad Q_-(t)=\sum_{n\ge0:\ u_n(t)<0}(at-n)H_n(t).
```

For $`t\in(T_m,T_{m+1})`$, $`m\ge0`$, the sums run over $`n\ge m+1`$ and $`0\le n\le m`$. The first converges with its derivative, as $`P_n\le q\,y^{-n}e^{(y-1)at}`$. From (2.1)-(2.3), $`H_0'=-(1-x)aH_0`$ and summation by parts:

```math
Q_+'=-a(m+1-at)E_{m+1}(t)H_m(t),\qquad Q_-'=a(m+1-at)H_m(t)+a\lambda_1t\,H_0(t).\qquad\text{(6.3)}
```

$`Q_+`$ and $`Q_-`$ are continuous at $`T_{m+1}`$, because the term that changes sum is $`0`$ there. On $`(T_m,T_{m+1})`$ the numbers $`|m+1-at|`$ and $`E_{m+1}`$ are bounded and $`H_m\le C(at)^{-3/2}`$, by Section 2; and $`tH_0`$ decays exponentially. So the derivatives are $`O(t^{-3/2})`$, and $`Q_\pm(t)\to Q_\pm`$ with $`Q_\pm(t)-Q_\pm=O(t^{-1/2})`$.

By Corollary 2.6 the terms with $`2l<|\zeta|\le\sqrt{at}`$ contribute at least $`c\sum\zeta^2(at)^{-3/2}\ge c'`$, and the terms of wrong sign ($`|\zeta|\le l`$) only $`O(t^{-3/2})`$. So $`Q_+,Q_->0`$.

### 6.3 Diffusive scaling

Let $`G_c(v,\tau)=\sqrt{2/\pi}\;v\,\tau^{-3/2}e^{-v^2/(2\tau)}`$.

**Lemma 6.1.** As $`N\to\infty`$, with $`at=N\tau`$ and $`n-at=v\sqrt N`$ ($`n`$ rounded to an integer): $`N\,P_n(t)\to Q_+G_c(v,\tau)`$, locally uniformly in $`(v,\tau)\in(0,\infty)^2`$. With $`n-at=-v\sqrt N`$: $`N\,H_n(t)\to Q_-G_c(v,\tau)`$.

*Proof.* We treat $`P`$; the differences for $`H`$ are noted at the end. Corollary 2.6 gives $`N\,P_n(t)\le C(v+lN^{-1/2})\tau^{-3/2}`$. Let $`Y_r`$ be the walk of Lemma 4.2 and $`\sigma`$ its stopping time.

(a) *Equicontinuity.* Fix $`\omega>0`$ and two points $`(n,t)`$, $`(n',t')`$ with $`v,\tau\in[\omega,1/\omega]`$, $`|\zeta-\zeta'|\le\chi\sqrt N`$ and $`0\le t'-t\le\chi N`$, where $`\chi\le\eta<\omega/(2a+2)`$. Run the walk from the first point for time $`r=\eta N/(1+a)`$ and from the second for time $`r+t'-t`$. The probability of $`\sigma`$ before the end is at most $`C\eta/\omega^2`$. The value of $`N\,P`$ at the stopping point or at the end is bounded in $`L^2`$ by $`C_\omega`$. The end positions differ by $`Z=(\zeta'-\zeta)-(N'_{t'-t}-a(t'-t))`$ with $`\mathbb E|Z|\le\chi\sqrt N+\sqrt{a\chi N}`$, so by Lemma 4.1 the laws differ by at most $`C(\chi/\eta)^{1/2}`$. As in Lemma 4.2,

```math
|N\,P_n(t)-N\,P_{n'}(t')|\le C_\omega\bigl(\eta^{1/2}+(\chi/\eta)^{1/4}\bigr).
```

Choose $`\eta`$ small, then $`\chi=\eta^3`$. So by Arzela-Ascoli each sequence of $`N`$'s has a subsequence along which $`N\,P_n(t)\to G(v,\tau)`$, locally uniformly, with $`G`$ continuous and $`0\le G\le Cv\tau^{-3/2}`$.

(b) *Semigroup.* Let $`0<\tau_0<\tau`$ and $`r=N(\tau-\tau_0)/a`$. Then $`P_n(t)=\mathbb E[P(Y_r);\sigma>r]+\mathbb E[P(Y_\sigma);\sigma\le r]`$, and the second term is at most $`C(N\tau_0)^{-3/2}=o(1/N)`$. By Donsker's theorem $`\zeta(Y_{Nr'/a})/\sqrt N\to v+B_{r'}`$ with $`B`$ a standard Brownian motion. The functional "the path stays positive" times $`G(\text{end point},\tau_0)`$ is almost surely continuous for the limit, and $`N\,P(Y_r)`$ is uniformly integrable by the linear bound and bounded second moments. So with $`K_s(v,w)=(2\pi s)^{-1/2}\bigl(e^{-(v-w)^2/2s}-e^{-(v+w)^2/2s}\bigr)`$:

```math
G(v,\tau)=\int_0^\infty K_{\tau-\tau_0}(v,w)\,G(w,\tau_0)\,dw .
```

(c) *Identification.* By (2.7), the bound near $`w=0`$ and Section 6.2, $`\int_0^\infty w\,G(w,\tau_0)\,dw=Q_+`$ for every $`\tau_0`$, and $`\int_{w>R\sqrt{\tau_0}}w\,G(w,\tau_0)\,dw\le C/R^2`$. Now $`K_{\tau-\tau_0}(v,w)/w`$ is bounded for $`\tau_0\le\tau/2`$ and tends to $`G_c(v,\tau)`$ when $`w,\tau_0\to0`$. Letting $`\tau_0\to0`$ gives $`G=Q_+G_c`$. The limit does not depend on the subsequence.

For $`H`$: use (2.2), and stop when $`\zeta`$ reaches $`-l`$ or when $`n`$ reaches $`0`$. At $`n=0`$ and times $`t`$ with $`at\ge N\tau_0`$, $`H_0`$ is exponentially small in $`N`$, so this changes nothing. ∎

### 6.4 From the diffusive scale to the wave scale

**Lemma 6.2.** There is $`C`$ with the following property. For all $`\varepsilon\in(0,1/4]`$, $`\zeta_0\ge4l+8`$ and all $`(n,t)`$ with $`n-at=\zeta_0`$ and $`|at-N|\le\zeta_0+1`$:

```math
\limsup_{N\to\infty}\Bigl|N^{3/2}P_n(t)-\sqrt{2/\pi}\;Q_+\zeta_0\Bigr|\le C(1+\varepsilon\zeta_0),
```

and the same for $`N^{3/2}H_n(t)`$ and $`Q_-`$ when $`n-at=-\zeta_0`$.

*Proof.* Let $`\varepsilon\le\varepsilon_0(a)`$ with $`a\varepsilon_0\le1/2`$, so that $`a\varepsilon N\le at/2+O(1)`$ for large $`N`$. For $`\varepsilon\in[\varepsilon_0,1/4]`$ the claim follows from Corollary 2.6, since $`C\zeta_0\le(C/\varepsilon_0)\varepsilon\zeta_0`$.

Let $`b=\varepsilon\sqrt N`$. Run $`Y`$ from $`(n,t)`$ until $`\sigma`$, the first exit of $`\zeta(Y)`$ from $`[l+1,b)`$, but at most until time $`t/2`$. The coordinate $`\zeta(Y)`$ moves up continuously and jumps by $`-1`$, so it exits at the top exactly at $`b`$ and at the bottom in $`[l,l+1)`$. Let $`p_{\mathrm{up}}`$ be the probability that the first exit (without the time limit) is at the top.

Optional stopping for $`\zeta(Y)`$ gives $`\zeta_0=b\,p_{\mathrm{up}}+O(1)`$, so $`p_{\mathrm{up}}=(\zeta_0+O(1))/b`$. Optional stopping for $`\zeta(Y)^2-ar`$ gives $`a\,\mathbb E\sigma\le b^2p_{\mathrm{up}}+(l+1)^2\le Cb\zeta_0`$, and from any start in the strip $`a\,\mathbb E\sigma\le b^2+C`$. So $`\mathbb P(\sigma>b^2/a)\le C\zeta_0/b`$, and by the Markov property $`\mathbb P(\sigma>\varepsilon N)\le C(\zeta_0/b)2^{-c'/\varepsilon}`$ for large $`N`$.

The contributions to $`P_n(t)=\mathbb E\,P(Y_{\mathrm{stop}})`$ are as follows.

- *Bottom exit:* at most $`CN^{-3/2}`$.
- *No exit, or exit after $`\varepsilon N`$:* here $`P\le C(b+l)N^{-3/2}\le C\varepsilon/N`$ (the times are at least $`t/2`$), in total at most $`C\zeta_0N^{-3/2}2^{-c'/\varepsilon}\le C\varepsilon\zeta_0N^{-3/2}`$.
- *Top exit before $`\varepsilon N`$:* by Lemma 6.1, $`N\,P=Q_+G_c(\varepsilon,\tau)+o(1)`$ with $`1-a\varepsilon-o(1)\le\tau\le1+o(1)`$, so $`N\,P=\sqrt{2/\pi}\,Q_+\varepsilon(1+O(\varepsilon))+o(1)`$. Multiply by the probability $`p_{\mathrm{up}}+O(\varepsilon\zeta_0/b)`$. The total is $`N^{-3/2}\bigl[\sqrt{2/\pi}\,Q_+(\zeta_0+O(1))(1+O(\varepsilon))+o(1)\zeta_0/\varepsilon\bigr]`$.

For $`H`$ the strip is $`(-b,-l]`$. The exit towards $`0`$ is exactly at $`-l`$, the other one lies in $`(-b-1,-b]`$, and $`n`$ stays away from $`0`$. ∎

**Proof of Theorem 2.** Take any sequence of $`N`$'s and a subsequence as in Lemma 3.1 (iii), with limit $`U`$ and zero $`z`$ of $`U_0`$. Then $`T_N-\delta N\to z`$ by Lemma 5.2. By Lemma 6.2 ($`N\to\infty`$, then $`\varepsilon\to0`$), $`|P_j(t)-\sqrt{2/\pi}\,Q_+\zeta|\le C`$ for the $`P`$-function of $`U`$, for $`j=0`$ and $`\zeta=-at\ge4l+8`$. So $`A_+=\sqrt{2/\pi}\,Q_+`$, and likewise $`A_-=\sqrt{2/\pi}\,Q_-`$. Now (6.2) gives $`e^{\lambda_2z}=Q_+/(2aD\,Q_-)`$, the same for every subsequence. ∎

## 7. Dependence of the offset on the prices (Theorem 3)

(1.1) is positively homogeneous, so $`T_n`$ depends on $`(d,q)`$ only through $`d/q`$. Fix $`q=1`$ and write $`u^d`$, $`T_n(d)`$, $`x_\infty(d)`$.

**Strictly decreasing.** Let $`0<d'<d`$. For $`c\ge0`$ let $`K(c)=e^{-Lc}-\lambda_1d'c`$. Then $`K(0)=1`$, and $`K`$ is continuous and decreasing with a zero, so there is $`c>0`$ with $`K(c)=d'/d`$. For $`0\le t\le c`$ and $`n\ge1`$, as long as $`u^{d'}_n\ge0`$ we have $`(u^{d'}_n)'\ge-\lambda_1d'-Lu^{d'}_n`$, so $`u^{d'}_n(c)\ge K(c)>0`$. (The solution of $`w'=-\lambda_1d'-Lw`$, $`w(0)=1`$, is positive up to $`c`$.) Compare on $`t\ge c`$ the solutions $`u^{d'}_n(t)`$ and $`K(c)u^d_n(t-c)`$. At $`n=0`$: $`-d'=-K(c)d`$. At $`t=c`$: $`u^{d'}_n(c)\ge K(c)`$. By (CP) $`u^{d'}_n(t)\ge K(c)u^d_n(t-c)`$, so

```math
T_n(d')\ge T_n(d)+c\quad\text{for all }n\ge1,\qquad\text{where } e^{-Lc}-\lambda_1d'c=d'/d.\qquad\text{(7.1)}
```

Hence $`x_\infty(d')\ge x_\infty(d)+c>x_\infty(d)`$.

**Onto: unbounded above.** Let $`d`$ be fixed and $`d'\to0`$ in (7.1). Then $`c\to\infty`$, since for each fixed $`c`$ we have $`K(c)\to e^{-Lc}>0`$ while $`d'/d\to0`$. So $`x_\infty(d')\to+\infty`$.

**Unbounded below.** Fix $`m\ge1`$ and $`\varepsilon>0`$. As $`d\to\infty`$, $`u^d/d`$ solves (1.1) with boundary value $`-1`$ and initial value $`1/d\to0`$. So $`u^d_m(\varepsilon)/d\to v_m(\varepsilon)`$, where $`v_0=-1`$ and $`v_n(0)=0`$. By induction $`v_n<0`$ for $`t>0`$: $`v_n'=\phi(v_{n-1})-c(t)v_n`$ with $`\lambda_1\le c\le L`$, $`v_n(0)=0`$, and $`\phi(v_{n-1})<0`$ for $`t>0`$. So for $`d`$ large $`u^d_m(\varepsilon)\le-1`$, and by monotonicity $`u^d_m(\varepsilon+t)\le-1`$ for all $`t\ge0`$. Compare $`u^d_{n+m}(t+\varepsilon)`$ with $`u^1_n(t)`$: at $`n=0`$ it is $`\le-1`$, at $`t=0`$ it is $`\le1`$. By (CP) $`u^d_{n+m}(t+\varepsilon)\le u^1_n(t)`$, so $`T_{n+m}(d)\le T_n(1)+\varepsilon`$ and $`x_\infty(d)\le x_\infty(1)+\varepsilon-\delta m`$. Here $`m`$ is arbitrary.

**Continuous.** On compact subsets of $`d\in(0,\infty)`$ all constants of Section 2 can be chosen uniform ($`l,C_1,C_2`$ and the constants of Corollary 2.6 are locally bounded functions of $`d`$), so $`Q_\pm(t)\to Q_\pm`$ uniformly there, by (6.3). For fixed $`t`$, $`Q_\pm(t)`$ is continuous in $`d`$: $`u_n(t)`$ is continuous in $`d`$; the sum $`Q_+(t)=\sum_n(n-at)u_n^+/g^+_n`$ is dominated by $`q\sum_n|n-at|\,y^{-n}e^{(y-1)at}`$; and $`Q_-(t)=\sum_n(at-n)u_n^-/g^-_n`$, with $`u_n^-=\max(-u_n,0)`$, is, for $`d`$ in a compact set, a finite sum, since $`u_n(t)>0`$ for $`n>at+l`$. So $`Q_\pm`$ and $`x_\infty`$ are continuous in $`d`$. ∎

## 8. Where to look first for an error

The steps to read most carefully are Lemma 4.2 with Step 2 of Proposition 5.1 (the uniform far-field ratio, and the compactness that keeps the contact point). For Theorem 2 they are also Lemma 6.1 (b) and Lemma 6.2. Theorem 1 (i) is elementary and rests on Propositions 2.4 and 2.5 only.
