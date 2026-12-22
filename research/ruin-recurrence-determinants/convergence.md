# The approximations converge

> **Status: weaker than the main proof.** This file was written by an AI referee and checked by one more AI session. The referee (Anthropic Claude) wrote parts A and B after checking [proof.md](proof.md). The session that built this page (also Claude) then rechecked every step by hand and tested the statements with its own program, [convergence.py](checks/convergence.py), which shares no code with the referee's. It found no gap, and it spelled out a few steps. **Part C was added by that session, and the first referee has not seen it.** Another AI referee (also Claude), on our other machine, checked all three parts later and found no error. Nothing here is in Lean. No human has reviewed it, and no separate search for prior work was made for it.

Notation is that of [proof.md](proof.md). The survival probability $`\varphi(u)`$ is nondecreasing in $`u`$ and at most 1. The rows $`v_u`$ satisfy (1) there, with positive weight $`a_u`$ on the row $`u+d`$. *Full* and *difference* refer to the two cases of the lemma.

In words:

* **A.** Solving the system with an idealized right side gives values that converge to the true survival probabilities.
* **B.** The four conjectures in Alencenovič's thesis are true as printed.
* **C.** Two short additions: a formula of Grigutis and Jankauskas without its moment condition, and the first sentence of a conjecture from 2020.

## A. Convergence

### A1. Full systems

Suppose $`\varphi(u)=v_u\cdot(\varphi(0),\ldots,\varphi(d-1))`$ with full rows. Solve the system with rows $`v_n,\ldots,v_{n+d-1}`$ and right side $`(1,\ldots,1)`$. Call the solution $`z_n`$, and put $`\varphi_n(u)=v_u\cdot z_n`$.

**Proposition A1.** For $`0\le u\le n+d-1`$,

```math
\varphi(n)\,\varphi_n(u)\le\varphi(u)\le\varphi_n(u)\le1 .
```

If (1) comes from the survival model, then $`\varphi_n(u)`$ is the probability of reaching level $`n`$ or more at the end of some cycle before ruin. It never increases with $`n`$, and it tends to $`\varphi(u)`$. No condition on the mean or on any moment is needed.

A cycle is one period with equal seasons, and two periods with alternating seasons. Ruin may happen in the middle of a cycle.

**Proof.** By the lemma, $`v_u=\sum_i w_iv_{n+i}`$ with $`w_i\ge0`$ and $`\sum_iw_i\le1`$. Hence $`\varphi_n(u)=\sum_iw_i`$ and $`\varphi(u)=\sum_iw_i\varphi(n+i)`$. Since $`\varphi(n)\le\varphi(n+i)\le1`$, the inequalities follow.

For $`u<n`$ let $`g(u)`$ be the probability of reaching level $`n`$ or more before ruin. Put $`g=1`$ at $`n,\ldots,n+d-1`$. The reserve rises by at most $`d`$ per cycle, so from below $`n`$ it enters inside this window. Looking one cycle ahead shows that $`g`$ satisfies (1) for all $`u<n`$. So $`g(u)=v_u\cdot(g(0),\ldots,g(d-1))`$ up to $`u=n+d-1`$. At the window this says that $`(g(0),\ldots,g(d-1))`$ solves the system with right side $`(1,\ldots,1)`$. The matrix is invertible, so $`g=\varphi_n`$.

To reach level $`n+1`$ or more one must first reach level $`n`$ or more. So $`\varphi_n(u)`$ does not increase with $`n`$. Its limit is the probability that every level is reached before ruin. A path that is ruined reaches only finitely many levels. A path that is never ruined exceeds every level, with probability one. This is because from any reserve a run of $`n`$ cycles, each with the largest possible rise, leads to level $`n`$ or more. Such a run has the same positive probability wherever it starts, so it occurs sooner or later with probability one. The limit is therefore $`\varphi(u)`$. $`\square`$

**Equal seasons.** Here $`d=2`$, and Cramer's rule gives, for **every** law with $`h_0>0`$,

```math
\varphi(0)=\lim_{n\to\infty}\frac{y_{n+1}-y_n}{D_n},\qquad
\varphi(1)=\lim_{n\to\infty}\frac{x_n-x_{n+1}}{D_n},
```

and both quotients tend to their limits without ever increasing. If the mean is 2 or more, both limits are zero, which is the true survival probability.

Grigutis and Jankauskas have these limits in Corollary 4. When odd claims are possible, they assume $`EZ^2<\infty`$. Their (11) assumes that the limits of $`x_n/D_n`$ and $`y_n/D_n`$ exist one by one. Those can fail to exist. For $`Z=0`$, the quotient $`y_n/D_n`$ alternates between 0 and −1. The differences above converge anyway.

### A2. The difference systems (8) and (9)

**Proposition A2.** Let $`E(X+Y)<4`$. Solve (8) or (9) with zero on the right side, and extend the solution $`\varphi_n`$ by the recurrences. Then for $`0\le u\le n+d-1`$,

```math
\lvert\varphi_n(u)-\varphi(u)\rvert\le\varphi(n+d-1)-\varphi(n)\longrightarrow0 .
```

**Proof.** Let $`e=\varphi_n-\varphi`$. Both functions satisfy the balance equation (7) with the same constant $`4-E(X+Y)`$, so the constant cancels and $`e(u)=v_u\cdot(e(0),\ldots,e(d-2))`$. By the lemma, $`v_u=\sum_ia_iv_{n+i}`$ and $`0=\sum_ib_iv_{n+i}`$, with nonnegative weights and $`\sum_ia_i=\sum_ib_i=1`$. Hence

```math
e(u)=\sum_i(a_i-b_i)\,e(n+i)=\sum_i(a_i-b_i)\bigl(e(n+i)-e(n)\bigr).
```

The zero right side means $`\varphi_n(n+i)=\varphi_n(n)`$. So each bracket is $`-(\varphi(n+i)-\varphi(n))`$, a number between $`-(\varphi(n+d-1)-\varphi(n))`$ and 0. Two averages of such numbers differ by at most $`\varphi(n+d-1)-\varphi(n)`$. This tends to zero, since $`\varphi`$ is nondecreasing and bounded. $`\square`$

The bound on the [main page](README.md) has a factor 2 here, so this is slightly better. The mean condition enters only through (7).

## B. The four conjectures in Alencenovič's thesis

The [thesis](https://epublications.vu.lt/object/elaba%3A107117703/MAIN#page=13) (Vilnius University, 2021, in Lithuanian) states four conjectures, called *Prielaida* 1 to 4, on pp. 12, 13 and 16. They concern full systems, before differences are taken. We paraphrase. "Alternating" means that the determinants have the sign pattern $`+,-,+,\ldots`$, and that the size at every second index never drops.

| Conjecture | Case | Matrix | Claim |
|---|---|---|---|
| 1 | $`s_0>0`$ | 4 by 4 | alternating from $`n=0`$, size at least 1 |
| 2 | $`s_0=0<s_1`$ | 3 by 3 | $`1\le D_n\le D_{n+1}`$ |
| 3 | $`x_0=y_0=0`$ and $`x_1,y_1>0`$, or $`y_0=y_1=0`$ and $`x_0,y_2>0`$ | 2 by 2 | alternating from $`n=0`$, size at least 1 |
| 4 | $`x_0=x_1=0`$ and $`y_0,x_2>0`$ | 2 by 2 | alternating from $`n=1`$, size at least 1 |

**Proposition B.** All four are true as printed, and the size never drops even from one index to the next. The mean condition is not needed for this.

**Proof.** Each is the full case of the lemma, with $`d=4,3,2,2`$. The rows start with unit rows, so the first determinant is 1. The sign factor per step is $`(-1)^{d-1}`$. It remains to see that the largest destination $`u+d`$ has positive weight at every reserve $`u`$ that is used. The total claim leading there is 0, 1, 2, 2.

* *Conjectures 1 and 2.* The weight is $`s_0`$ or $`s_1`$, as in §2 of the proof.
* *Conjecture 3.* The weight is $`s_2`$, unless the first claim alone can ruin. That would need $`X=2`$, $`Y=0`$ at reserve 0. But $`y_0=0`$ here. And $`s_2`$ is $`x_1y_1`$ in the first case and $`x_0y_2`$ in the second, so it is positive.
* *Conjecture 4.* Here $`X\ge2`$, so $`\varphi(0)=0`$ and the system starts with $`\varphi(1),\varphi(2)`$. The recurrence is used from reserve 1 on. There a first claim of 2 does not ruin, and the weight is $`s_2=x_2y_0>0`$. Shift all indices by one and apply the lemma. $`\square`$

Proposition A1 applies to all four systems. In case 4 this holds with the same shift.

## C. Two additions, not seen by the referee

### C1. The closed formulas need only $`EZ<2`$

Corollary 4 of Grigutis and Jankauskas also evaluates the limits. When odd claims are possible, let $`-1/\alpha\in(-1,0)`$ be the root of $`H(s)=s^2`$, where $`H(s)=E s^Z`$. Then

```math
\varphi(0)=\frac{\alpha(2-EZ)}{1+\alpha},\qquad
\varphi(1)=\frac{2-EZ}{h_0(1+\alpha)} .
```

They assume $`EZ<2`$ and $`EZ^2<\infty`$. The second condition can be dropped. As before, $`h_0>0`$.

**Proof.** For $`\lvert s\rvert<1`$ let $`\Phi(s)=\sum_{u\ge0}\varphi(u)s^u`$. Multiply $`\varphi(u)=\sum_{j=1}^{u+2}h_{u+2-j}\varphi(j)`$ by $`s^{u+2}`$ and add over $`u\ge0`$:

```math
\Phi(s)\bigl(H(s)-s^2\bigr)=\varphi(0)H(s)+h_0\varphi(1)s .
```

A root in $`(-1,0)`$ exists, since $`H(0)=h_0>0`$ and $`H(-1)<1`$. At $`s=-1/\alpha`$ the left side is zero, and $`H(s)=1/\alpha^2`$, so $`h_0\varphi(1)=\varphi(0)/\alpha`$. Now let $`s\to1`$ from below. Since $`\varphi(u)\to1`$ when $`EZ<2`$, we have $`(1-s)\Phi(s)\to1`$. Also $`(H(s)-s^2)/(1-s)\to2-EZ`$. So $`\varphi(0)+h_0\varphi(1)=2-EZ`$. Solve the two equations. $`\square`$

### C2. A conjecture from 2020 for larger premiums

[Grigutis and Šiaulys](https://mdpi-res.com/d_attachment/symmetry/symmetry-12-02111/article_deploy/symmetry-12-02111-v2.pdf#page=8) treat a premium $`\kappa\ge3`$ with equal seasons. Conjecture 2 on p. 8 begins:

> If h0 > 0 and κ ∈ {3, 4, . . .} then the matrix (17) is non-singular for all n ∈ N0.

**This sentence is true.** With $`H(i)=P(Z\le i)`$, the table on p. 7 starts with $`\kappa-1`$ unit rows and then the row $`-(1,H(\kappa-2),\ldots,H(1))/h_0`$. This is the difference case of the lemma with $`d=\kappa`$ and weights $`\ell=(1,H(\kappa-2),\ldots,H(1),h_0)`$. The later rows satisfy (1) with weights $`h_k`$. So the determinant has sign $`(-1)^{(\kappa-1)(n+1)}`$, and its size is more than 1 and never drops.

The conjecture goes on, for $`\kappa=3`$, with strict inequalities for determinants of two rows. We do not settle these. For zero claims the rows repeat with period three and there is equality, so some condition is needed to exclude that case. See [CONJECTURES.md](CONJECTURES.md).

## What was checked by program

[convergence.py](checks/convergence.py) builds the reserve process from pairs of claims. It uses exact fractions unless stated otherwise.

* **A1 and B.** 175 random laws in seven cases, among them laws that violate the mean condition. The chain gives the same rows as the recursions printed in the thesis. Signs, growth and the bounds hold for all $`n`$ up to 14. The solution of the small system agrees exactly with the probability of reaching level $`n`$, found from a separate linear system.
* **A2.** 24 random laws, $`n\le10`$. The true survival probability is known there up to a proved relative error of $`10^{-6}`$.
* **Infinite variance.** $`H(s)=s+\tfrac12(1-s)^{3/2}`$ has mean 1 and infinite variance. C1 gives $`\varphi(0)=0.60961`$ and $`\varphi(1)=0.78078`$. The quotients in A1 decrease towards these values, but slowly:

| $`n`$ | for $`\varphi(0)`$ | for $`\varphi(1)`$ |
|---|---|---|
| 10 | 0.66572 | 0.85259 |
| 50 | 0.63462 | 0.81280 |
| 200 | 0.62198 | 0.79662 |
| 400 | 0.61832 | 0.79193 |

  These values use high-precision decimals.
* **C2.** 80 random laws for premiums 3 to 6 and $`n\le13`$.

The referee's own program is [ext.py](audit-opus/programs/ext.py).

## Not covered

Rounding errors, uncertain claim probabilities, and how fast the approximations converge without knowing how heavy the tails are.
