# Adding a resident when several mutants are present

> **Status** — written by an AI referee, then checked by one more AI session and by another on a second machine. No human review. These results are outside the [Lean proof](lean/faithfulness.md). The checking session shortened one inequality in the linear case.

Suppose there are $`k`$ mutants. Add one resident and keep the number of mutants fixed. The starting *fraction* of mutants goes down. Does their chance of taking over go down too?

Write $`h_N(k)`$ for that chance before the addition. In both theorems below, $`a\le c`$ and $`b\le d`$ in the [payoff table](README.md#exact-statement). The payoffs and intensity are fixed. Use **mean payoffs against all other individuals**, excluding self-play.

**Theorem 1.** With positive payoffs, fitness $`1-w+w\pi`$ for mean payoff $`\pi`$, $`0\le w\le1`$ and birth–death updating as in the [main proof](proof.md),

```math
h_{N+1}(k)<h_N(k)\qquad(N\ge2,\quad 1\le k<N).
```

**Theorem 2.** The same conclusion holds for arbitrary real payoffs and $`w\ge0`$ under either of these rules.

- Choose a parent with fitness $`\exp(w\pi)`$ and replace a uniformly chosen individual.
- Choose a uniform ordered pair of distinct individuals. The first copies the second with probability $`1/(1+\exp[-w(\pi_2-\pi_1)])`$ (the Fermi rule).

For both rules the ratio of the probability of losing a mutant to that of gaining one at count $`i`$ is

```math
\gamma_i=\exp\big(w(\pi_B-\pi_A)\big).
```

For copying, the two orientations of a mixed pair occur equally often. Divide the two copying probabilities to get the ratio. This equivalence and the fixation formula are [prior work](PRIOR_WORK.md). Using total payoffs with the same intensity across sizes would change the comparison.

## Two ways to compare partial sums

Set $`m=N-1`$ and $`t_j=\prod_{i=1}^j\gamma_i`$ for $`0\le j\le m`$, with $`t_0=1`$. Primes indicate size $`N+1`$, where the last index is $`m+1`$. By the [first-step equations](proof.md#1-a-shifted-product), successive differences of the fixation probabilities are proportional to these products. Thus

```math
A=\sum_{j<k}t_j,\qquad B=\sum_{j=k}^m t_j,\qquad
S=A+B,\qquad h_N(k)=A/S .
```

Define $`A',B',S'`$ likewise, with $`t'_{m+1}`$ included in $`B'`$. For $`0\le j\le m`$ put

```math
Q_j=t'_j/t_j,\qquad W_j=t'_{j+1}/t_j .
```

The single-mutant comparison gives $`S'>S`$ when it applies. For several mutants the numerator can grow too.

**Lemma V.** Suppose $`Q`$ is nonincreasing and then nondecreasing, allowing either part to be empty. If $`S'>S`$, then $`A'/S'<A/S`$.

Indeed $`\lambda=S'/S>1=Q_0`$. Once $`Q_j`$ reaches $`\lambda`$ it stays at or above it. If all $`Q_j`$ with $`j<k`$ are below $`\lambda`$, then $`A'<\lambda A`$. Otherwise $`B'\ge\lambda B+t'_{m+1}>\lambda B`$. Both give the conclusion.

**Lemma H.** Put $`q=\max_{i<k}Q_i`$. Suppose that among $`k\le j\le m`$ the indices with $`Q_j<q`$ form a final segment $`J+1,\ldots,m`$, possibly empty. If $`W_j\ge q`$ on this segment, then $`A'/S'<A/S`$.

Indeed $`A'\le qA`$. Shift the comparison by one on the final segment only. Since $`k-1\le J\le m`$,

```math
B'=\sum_{j=k}^{J}Q_jt_j+t'_{J+1}+\sum_{j=J+1}^{m}W_jt_j>qB.
```

The middle term gives strictness even when either sum is empty. Thus $`B'/A'>B/A`$, as needed.

## Proof of Theorem 1

Use effective entries $`u\mapsto1-w+wu`$. Write $`\Delta=bc-ad`$, and for $`1\le j\le m`$ put

```math
F_j=a(j-1)+b(m+1-j),\qquad G_j=cj+d(m-j).
```

The ratios on the two grids are

```math
\gamma_j=\frac{G_j}{F_j},\qquad
\gamma'_j=\frac{G_j+d}{F_j+b},\qquad
\gamma'_{j+1}=\frac{G_j+c}{F_j+a}.
```

Since $`Q_j/Q_{j-1}=\gamma'_j/\gamma_j`$ and $`W_j/W_{j-1}=\gamma'_{j+1}/\gamma_j`$, the signs of their changes are respectively the signs of

```math
\begin{aligned}
dF_j-bG_j&=d(b-a)-\Delta j,\\
cF_j-aG_j&=c(b-a)+\Delta(m-j).
\end{aligned}
```

**If $`\Delta\le0`$ or $`a\ge b`$.** When $`\Delta\le0`$ the first expression is nondecreasing in $`j`$. When $`\Delta>0`$ and $`a\ge b`$ it is negative. Either way Lemma V applies because the [single-mutant theorem](proof.md) gives $`S'>S`$.

**If $`\Delta>0`$ and $`a<b`$.** Now $`Q`$ rises and then falls, allowing ties and empty parts. The second expression is positive, so $`W`$ increases. For $`q`$ as in Lemma H, any $`j\ge k`$ with $`Q_j<q`$ must come after a strict decrease has begun. Such indices form a final segment.

If that segment is nonempty, let $`\ell`$ be the first index with $`dF_\ell-bG_\ell<0`$. Then $`Q_{\ell-1}`$ is a global maximum. We have $`G_\ell/F_\ell>d/b\ge1`$. Adding $`d`$ to the numerator and $`b`$ to the denominator still leaves $`\gamma'_\ell>1`$. Hence for every index in the segment,

```math
W_j\ge W_{\ell-1}=Q_{\ell-1}\gamma'_\ell>Q_{\ell-1}\ge q.
```

Lemma H proves the claim, also when the segment is empty.

## Proof of Theorem 2

Multiply each payoff by $`w`$ and use the same letters for the scaled values. Set

```math
u=c-a\ge0,\quad v=d-b\ge0,\quad \kappa=u-v,\quad
\delta=a-b,\quad K_j=\kappa j(j+1)/2+\delta j.
```

Excluding self-play gives $`\log\gamma_i=v+(\kappa i+\delta)/m`$. Sum to get $`\log t_j=vj+K_j/m`$. Subtraction at adjacent sizes gives, with $`M=m(m+1)`$,

```math
\begin{aligned}
M\log Q_j&=-K_j,\\
M\log W_j&=Mv+\kappa(j+1)(2m-j)/2+\delta(m-j).
\end{aligned}
```

**If $`\kappa\le0`$.** The increments $`\kappa j+\delta`$ of $`K`$ are nonincreasing, so $`Q`$ has the shape in Lemma V. To see $`S'>S`$, consider two cases.

- If $`\delta<0`$, then $`K_j\le0`$. Thus $`t'_j\ge t_j`$ for $`j\le m`$, with $`t'_{m+1}>0`$ left over.
- If $`\delta\ge0`$, then $`0\le(j+1)(2m-j)\le M`$ because the difference from the upper bound is $`(m-j)(m-j-1)\ge0`$ for integer indices. As $`\kappa\ge-v`$, we get $`\log W_j\ge v/2\ge0`$. Thus $`t'_{j+1}\ge t_j`$, with $`t'_0=1`$ left over.

Apply Lemma V.

**If $`\kappa>0`$.** Choose $`i<k`$ with $`Q_i=q`$ in Lemma H. For $`j\ge k`$, the inequality $`Q_j<q`$ means $`K_j>K_i`$. After division by $`j-i>0`$ this is

```math
\delta>-\kappa(i+j+1)/2.
```

It persists for every larger $`j`$. Since $`m-j+i\ge0`$,

```math
\begin{aligned}
M\log(W_j/Q_i)
 &= Mv+\tfrac{\kappa}{2}\big[(j+1)(2m-j)+i(i+1)\big]+\delta(m-j+i)\\
 &\ge Mv+\tfrac{\kappa}{2}m(j+1-i)>0.
\end{aligned}
```

Here $`(j+1)(2m-j)+i(i+1)-(i+j+1)(m-j+i)=m(j+1-i)`$. This proves the shifted bound in Lemma H and completes the proof.

## Limits

All three examples use $`w=1`$ and linear fitness. For each, $`\rho_N=h_N(1)`$.

**Death before birth.** Use $`(a,b;c,d)=(1,100;2,101)`$. Calculate fitness before anyone dies. Choose one individual uniformly to die, then let the survivors compete in proportion to those fitnesses. At size two the sole survivor takes over, so $`\rho_2=1/2`$. At size three the fitness pairs at one and two mutants are $`(100,103/2)`$ and $`(101/2,2)`$. The probabilities of gaining and losing a mutant are respectively $`(400/909,1/3)`$ and $`(1/3,8/315)`$. Hence

```math
\rho_3=\left(1+\frac{303}{400}+\frac{303}{400}\frac{8}{105}\right)^{-1}
=\frac{14000}{25413}>\frac12 .
```

**Neither inequality alone guarantees decline.** The general failure of each single condition follows from Pires and Broom's [Table 2](https://arxiv.org/pdf/2207.07716#page=6) and [Theorem 3](https://arxiv.org/pdf/2207.07716#page=13). The first matrix below is their [Figure 1](https://arxiv.org/pdf/2207.07716#page=7) example with shape UD0. The table below gives exact evaluations of the birth–death formula.

| Inequality retained | Payoffs in row order | Increase |
|---|---|---|
| $`b\le d`$ | $`(13,1/2;3,1)`$ | $`\rho_2=1/7<9/61=\rho_3`$ |
| $`a\le c`$ | $`(2,4;3,1)`$ | $`\rho_4=192/391<56/111=\rho_5`$ |

**Dominance is sufficient.** It is not necessary for one mutant. For example, $`a>d>b>c`$ satisfies [Pires and Broom's Theorem 1](https://arxiv.org/pdf/2207.07716#page=7) even though $`a>c`$.

## Checks

[Independent exact checks](checks/independent.py) solve the first-step equations backwards from fixation and compare with products computed from the transitions. For integer payoffs and a comparison of sizes $`N,N+1`$, taking $`w=N(N-1)\log 2`$ makes both sets of exponential fitnesses integer powers of two. This permits exact checks of both rules in Theorem 2, including negative payoffs. The [referee's program](audit-opus/ref_check.py) also tests real-valued examples at 60-digit precision and expands the polynomial identities in the longer original argument.
