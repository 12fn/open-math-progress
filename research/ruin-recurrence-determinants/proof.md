# Proofs

> **Status.** Written by an AI agent and read by two AI referees, who found no gap. No human has reviewed it. The first referee's one correction to this file is applied (the third misprint in §2). The wording has been edited lightly since. Lean checks part of it, see [lean/faithfulness.md](lean/faithfulness.md).

The idea: every earlier coefficient row is a weighted average of the current rows and zero. So the simplex spanned by the current rows can only grow, and its signed volume is the determinant.

## Main result

Use the row and column orders in [Grigutis and Jankauskas, (5)–(8)](https://arxiv.org/pdf/2102.06987v3#page=3) and [Alencenovič and Grigutis, (8) and (9)](https://arxiv.org/pdf/2104.14771v1#page=6). All claim sizes are nonnegative integers, premium is two per period, and survival requires strictly positive reserve after **each** period. Write $`H_n`$ for the first determinant and $`D^{(8)}_n,D^{(9)}_n`$ for the latter two.

**Theorem.** For each of the following sequences $`T`$, one has $`1\le T_n\le T_{n+1}`$ for every integer $`n\ge0`$.

| Claims and hypotheses | $`T_n`$ |
|---|---|
| i.i.d. $`Z`$, $`h_0=P(Z=0)>0`$ | $`(-1)^n H_n`$ |
| independent alternating $`X,Y`$, $`s_0=P(X+Y=0)>0`$ | $`(-1)^{n+1}D^{(8)}_n`$ |
| independent alternating $`X,Y`$, $`s_0=0<s_1=P(X+Y=1)`$ | $`D^{(9)}_n`$ |

The two seasonal conjectures are stated in a paper that assumes $`E(X+Y)<4`$. The inequalities need no condition on moments. Dropping it concerns the recurrences only. The link to survival probabilities still needs $`E(X+Y)<4`$, see §4.

Thus homogeneous Conjecture 1 and seasonal Conjecture 2 hold. For seasonal Conjecture 1, as printed in arXiv version 1, the signs are reversed at **every** index. In particular all three matrices are nonsingular. The explicit inequalities in the second case are

```math
 D^{(8)}_{2n+2}\le D^{(8)}_{2n}\le -1,
 \qquad 1\le D^{(8)}_{2n+1}\le D^{(8)}_{2n+3}.
```

## 1. An elementary determinant lemma

Fix $`d\ge2`$. Consider real row vectors satisfying, for $`u\ge0`$,

```math
 v_u=\sum_{j=0}^{u+d}p_{uj}v_j,\qquad
 p_{uj}\ge0,\quad \sum_j p_{uj}\le 1,\quad a_u=p_{u,u+d}>0.\qquad\text{(1)}
```

The sums run only over the indicated indices. The first $`d`$ rows determine all subsequent rows by solving for the last term. Use zero-based unit rows $`e_i`$.

* **Full rows.** Work in $`\mathbb R^d`$ with $`v_i=e_i`$ for $`0\le i<d`$. Let $`F_n`$ be the determinant with rows $`v_n,\ldots,v_{n+d-1}`$.
* **Differences.** Work in $`\mathbb R^{d-1}`$ with $`v_i=e_i`$ for $`0\le i<d-1`$. Choose $`v_{d-1}`$ by $`\sum_{i=0}^{d-1}\ell_i v_i=0`$, where $`\ell_i\ge0`$ and $`\ell_{d-1}>0`$. Let $`F_n`$ be the determinant with rows $`v_{n+i}-v_n`$ for $`1\le i<d`$, in increasing order.

In both cases

```math
 F_{n+1}=(-1)^{d-1} r_n F_n,\qquad 1\le r_n\le 1/a_n.\qquad\text{(2)}
```

The initial determinants are $`1`$ for full rows and

```math
 F_0=(-1)^{d-1}\frac{\sum_{i=0}^{d-1}\ell_i}{\ell_{d-1}}\qquad\text{(3)}
```

for differences.

**Proof.** In the full case let $`K_n`$ be the convex hull of the current $`d`$ rows and the origin. In the difference case take just the hull of the $`d`$ rows. We prove inductively that $`K_n`$ contains zero and every row up to $`n+d-1`$. This holds at zero, since in the difference case the normalized weights $`\ell_i/\sum_j\ell_j`$ express zero as a convex combination.

In (1) at $`u=n`$, reserve the term $`a_n v_{n+d}`$ and put the missing probability mass at zero. By induction, every other term uses a point of $`K_n`$. Expand each such point by a convex combination of the defining vertices. This gives

```math
 v_n=a_n v_{n+d}+b_0v_n+\sum_{i=1}^{d-1}b_i v_{n+i}+b_*\mathbf 0,
 \qquad b_i,b_*\ge0,\quad b_*+\sum_{i=0}^{d-1} b_i=1-a_n.\qquad\text{(4)}
```

Here $`b_*=0`$ in the difference case, since even zero was expanded in current rows. In particular $`a_n\le1-b_0\le1`$. Move $`b_0 v_n`$ to the left and divide by $`1-b_0`$. This expresses $`v_n`$ in $`K_{n+1}`$. The other defining vertices are retained, so $`K_n\subseteq K_{n+1}`$, proving the induction.

In the full case use the rows as they stand. For differences lift each row to $`(1,v_j)`$. The determinant of the $`d`$ lifted rows equals $`F_n`$ by subtracting the first row from each later row and expanding in column one. Equation (4) holds for these lifted rows with the same coefficients because they sum to one and $`b_*=0`$. In either case substitute (4) in the first row of the determinant. The retained-row terms vanish by repetition, and in the full case the zero term vanishes too. Moving the new row from first to last takes $`d-1`$ swaps, so

```math
 (1-b_0)F_n=a_n(-1)^{d-1}F_{n+1}.
```

This proves (2) without assuming invertibility at any stage.

For (3), add $`\ell_i/\ell_{d-1}`$ times lifted row $`i`$ to the last lifted row for each $`i<d-1`$. The last row becomes $`(\sum_i\ell_i/\ell_{d-1},0,\ldots,0)`$. Its first-column cofactor is $`(-1)^{d-1}`$ times the unit determinant. This proves (3). $`\square`$

## 2. Identification of the exact matrices

**Homogeneous.** Write $`h_k=P(Z=k)`$. In the source's notation $`v_j=(x_j,y_j)`$ starts with $`e_0,e_1`$. Equations (5) and (6) are exactly

```math
 v_u=\sum_{j=1}^{u+2}h_{u+2-j}v_j.
```

Thus (1) holds with $`p_{u0}=0`$, $`d=2`$ and $`a_u=h_0`$. The full determinant is (8) of that paper. Equations (2)–(3) of this proof give $`H_0=1`$ and a negative multiplier of magnitude at least one at each step. This proves the first assertion, including even support, without asymptotics. More generally replacing $`2`$ by any $`d\ge2`$ and using the $`d`$ initial unit rows proves the inequalities for a general premium in Conjecture 2 of [Coffman, p. 3](https://epublications.vu.lt/object/elaba%3A193202981/MAIN#page=3) under $`h_0>0`$.

**Alternating.** Use $`x_i=P(X=i)`$, $`y_i=P(Y=i)`$, $`s_i=\sum_{j=0}^i x_jy_{i-j}`$, $`S(t)=\sum_{i=0}^t s_i`$, and $`\bar X(t)=P(X>t)`$. Put

```math
 A=S(2)+\bar X(2)y_0+\bar X(1)y_1,
 \qquad L=S(1)+\bar X(1)y_0.
```

Take $`m=0`$ or $`1`$ for the least possible cycle claim, $`d=4-m`$ and $`a=s_m`$. The table defining seasonal (8) has rows $`v_i=(\alpha_i,\beta_i,\gamma_i)`$, starting with $`e_0,e_1,e_2, -(1,A,L)/s_0`$. The table defining (9) uses $`v_i=(\bar\alpha_i,\bar\beta_i)`$, starting with $`e_0,e_1,-(1,A)/L`$, since $`s_0=0`$. These are precisely the difference initialization for

```math
 \ell=(1,A,L,s_0)\quad(m=0),\qquad
 \ell=(1,A,L)\quad(m=1).
```

All entries are nonnegative, and in the second case $`L\ge s_1>0`$. This includes both $`x_0=0<y_0`$ and $`y_0=0<x_0`$. Only these coefficient columns enter the determinants. The balance equation (7) has a separate constant term, which contributes to none of them.

At reserve $`u`$, retain a pair of claims $`(i,k)`$ with weight $`x_i y_k`$ precisely when $`u+2-i>0`$ and $`j=u+4-i-k>0`$. Sum the weights at each destination $`j`$ to obtain $`p_{uj}`$, setting $`p_{u0}=0`$. These numbers are nonnegative with sum at most one. The largest destination $`u+d`$ has weight $`s_m`$, since $`i+k=m\le1`$ always passes the first test. Among paths ending positive, failure of the first test requires $`i\ge u+2`$ and $`i+k\le u+3`$. The excluded pairs are $`(u+3,0),(u+2,1)`$ at destination 1 and $`(u+2,0)`$ at destination 2. Consequently for $`r=u+d`$ the forward form of (1) is

```math
 s_m v_r=v_{r-d}-\sum_{j=1}^{r-1}s_{r+m-j}v_j
 +(x_{r+m-1}y_0+x_{r+m-2}y_1)v_1+x_{r+m-2}y_0v_2.\qquad\text{(5)}
```

For $`m=0`$ the corrections act on unit rows 1 and 2. For $`m=1`$ they act on $`(0,1)`$ and $`(\bar\alpha_2,\bar\beta_2)`$ respectively, giving both barred recursions including the $`x_{r-1}y_0v_2`$ term. Thus (5) reproduces the actual definitions on pp. 5–6. The matrices on pp. 6–7 use the differences in exactly the order of the lemma.

Three small misprints in arXiv version 1 matter when comparing formulas. The last line of (3) in the seasonal preprint prints a minus before $`\varphi(n-4)`$, inconsistent with (2) and the subsequent coefficient definitions. The displayed $`\bar\delta_n`$ recurrence before (9) divides by $`s_0`$ in a case where $`s_0=0`$. Neither line is needed. The $`\bar\alpha_n`$ recurrence on p. 6 also prints $`\alpha_{n-3}`$ without its bar. We read it as $`\bar\alpha_{n-3}`$, as equation (2) requires. Otherwise we use the printed coefficient tables and recursions unchanged.

Now the initial determinant formula (3) of the lemma gives

```math
 D^{(8)}_0=-\frac{1+A+L+s_0}{s_0},\qquad
 D^{(9)}_0=\frac{1+A+L}{L}.
```

The factor in (2) is negative for $`d=4`$ and positive for $`d=3`$. This proves all three assertions. Taking two consecutive steps preserves sign and increases magnitude weakly, giving the claimed parity comparisons with the correction for (8). $`\square`$

## 3. A counterexample to the printed sign

Take $`X=Y=0`$ almost surely, independently. Then $`s_0=A=L=1`$ and $`E(X+Y)=0<4`$. The fourth row is $`(-1,-1,-1)`$. At $`n=0`$ the matrix in (8) is

```math
 \begin{pmatrix}-1&1&0\\-1&0&1\\-2&-1&-1\end{pmatrix},
 \qquad \det=-4.
```

In particular $`1\le D^{(8)}_0`$ fails. For these laws (1) is $`v_{u+4}=v_u`$, so even strict growth of the magnitude cannot be required.

## 4. A consequence for errors in the right-hand side

Let $`M_n`$ be the matrix defining $`F_n`$ in the lemma. In the full case $`\|M_n^{-1}\|_\infty\le1`$ and in the difference case $`\|M_n^{-1}\|_\infty\le2`$, where the matrix norm is maximum absolute row sum. Indeed each initial unit row belongs to $`K_n`$. For full rows this writes $`e_i`$ as a nonnegative combination of the rows of $`M_n`$ with sum at most one. The coefficients are $`e_i M_n^{-1}`$. For differences write both $`e_i`$ and zero as convex combinations of the $`d`$ window rows. Subtract their weights, obtaining a vector of sum zero and absolute sum at most two. Dropping its first coordinate expresses $`e_i`$ in the difference rows with that same bound. Thus an additive error in the right-hand side has a uniform absolute error bound for the exact solve. If $`E(X+Y)<4`$, the exact right-hand side of (8) and (9) has entries $`\varphi(n+i)-\varphi(n)`$. Here $`\varphi(u)`$ is the probability of survival from reserve $`u`$, which is nondecreasing and bounded, so these entries tend to zero. Replacing them by zero therefore gives an error of at most $`2\max_i(\varphi(n+i)-\varphi(n))`$ in each initial value, which tends to zero.

These estimates do not bound $`\|M_n\|_\infty`$ or the errors in constructing its entries.

## 5. How the finite check works

For a fixed law and $`n`$, take variables $`f_0,\dots,f_{n+d-1}`$. Stack the balance constraint when present and the $`n`$ residuals of (1) into a matrix $`R`$. Let $`I_0`$ select the free initial coordinates and let $`J`$ select the terminal rows or take the terminal differences. Stacking $`I_0`$ below $`R`$ gives an invertible square matrix by forward solution. The linear map taking $`(Rf,I_0f)`$ to $`(Rf,Jf)`$ is block lower triangular with diagonal blocks identity and $`M_n`$, because at zero residuals the coefficients are exactly the recurrence columns. Therefore

```math
 F_n=\frac{\det\binom{R}{J}}{\det\binom{R}{I_0}}.
```

The checker evaluates this ratio by integer elimination after common row scaling. It counts claim pairs directly, using $`A=P(Y\le1)+P(X=0,Y=2)`$ and $`L=P(Y=0)+P(X=0,Y=1)`$, obtained by partitioning the events in their definitions. This computation is independent of the forward generator. No sampled case is required for the theorem.
