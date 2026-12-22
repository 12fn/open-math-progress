# Strict decline of fixation probability under row dominance

**Theorem.** A well-mixed population of size $`N\ge2`$ plays a symmetric game with positive payoff matrix

```math
\begin{pmatrix}a&b\\ c&d\end{pmatrix}.
```

Each individual's fitness is $`1-w+w\cdot(\text{mean payoff})`$, with the mean taken over all other individuals. Use birth proportional to fitness and uniform death, with the same matrix and the same $`w\in[0,1]`$ at both sizes. Let $`\rho_N`$ be the probability that one A fixes among $`N-1`$ residents B. If $`a\le c`$ and $`b\le d`$, then

```math
\rho_{N+1}<\rho_N .
```

This includes strict domination in [Pires and Broom, Table 2 and §3.1.1](https://arxiv.org/pdf/2207.07716#page=11). The three rows marked “tested” are $`c>a>d>b,\ c>d>a>b,\ d>b>c>a`$.

## 1. A shifted product

Replace each entry $`u`$ by $`1-w+wu`$. Averaging these entries gives precisely the stipulated fitness because the weights in each average sum to one. The new entries are positive, and both weak inequalities persist, even at $`w=0`$. Henceforth the letters denote these effective entries. No condition on the sign of the original determinant will be used.

Set $`m=N-1`$, $`x_j=j/m`$, and define

```math
 A(x)=ax+b(1-x),\qquad B(x)=cx+d(1-x),\qquad R(x)=B(x)/A(x).
```

Write $`A_j=A(x_j)`$, and similarly for $`B_j,R_j`$. At state $`i`$ with $`1\le i\le m`$, the A fitness is $`A_{i-1}`$, while the B fitness is $`B_i`$. Indeed an A has $`i-1`$ other A players, and a B has $`i`$. If the total fitness is $`H`$, the up and down probabilities are $`i A_{i-1}(N-i)/(HN)`$ and $`(N-i)B_i i/(HN)`$. Their down/up ratio is $`B_i/A_{i-1}`$.

For completeness, if $`h_i`$ is the probability of eventual fixation from $`i`$, first-step conditioning gives

```math
 h_{i+1}-h_i=(B_i/A_{i-1})(h_i-h_{i-1}).
```

The increments sum to $`h_N-h_0=1`$, and the first is $`\rho_N`$. Thus, as in [equations (8)–(10)](https://arxiv.org/pdf/2207.07716#page=4),

```math
 \frac1{\rho_N}=\sum_{j=0}^m\prod_{i=1}^j\frac{B_i}{A_{i-1}}.
```

The factor $`A_i/A_{i-1}`$ telescopes, including the empty product since $`A_0=b`$. Consequently

```math
 P_j=\prod_{i=1}^j R_i,\qquad T_j=A_jP_j,\qquad
 S_m=\sum_{j=0}^m T_j=\frac b{\rho_N}.
```

We only need $`S_{m+1}>S_m`$.

Use a prime to denote the grid of size parameter $`m+1`$, so $`x'_j=j/(m+1)`$. For $`0\le j\le m`$,

```math
 x'_j\le x_j\le x'_{j+1}.
```

Both affine functions are positive on the unit interval and $`B\ge A`$ there. Thus $`R\ge1`$ and the products on either grid are nondecreasing in their index. Also

```math
 R(y)-R(x)=\frac{\Delta(y-x)}{A(y)A(x)},\qquad \Delta=bc-ad .
```

This makes it possible to compare the products even when the individual down/up ratios are inconvenient.

## 2. Nonincreasing ratio

Suppose $`\Delta\le0`$. Then $`P'_j\ge P_j`$ by comparing each factor at the same index. The new endpoint pays for all possible decreases in the weights. In fact

```math
 A'_j+\frac a{m+1}-A_j
 =\frac{a(1-x_j)+b x_j}{m+1}>0 .
```

Multiplying by $`P_j>0`$ and using $`P_j\le P'_j\le P'_{m+1}`$ gives

```math
 T_j<T'_j+\frac{aP'_{m+1}}{m+1}.
```

There are $`m+1`$ such strict inequalities, and $`aP'_{m+1}=T'_{m+1}`$. Summing proves the assertion.

## 3. Nondecreasing ratio

Suppose $`\Delta\ge0`$. Now $`R'_{i+1}\ge R_i`$ for $`1\le i\le m`$. The extra factor $`R'_1\ge1`$ yields

```math
 P'_{j+1}\ge P_j\qquad(0\le j\le m).
```

If $`a\ge b`$, then $`A'_{j+1}\ge A_j`$ as well. Sum $`T'_{j+1}\ge T_j`$ and include $`T'_0=b>0`$.

**Decreasing weight.** It remains to treat $`a\le b`$. Here comparing the whole term after shifting may lose weight. Put

```math
 r=d/b\ge1,\qquad s=\Delta/b\ge0,\qquad
 U_j=A_j r^j,\qquad V_j=T_j-U_j.
```

The identity $`B(x)=rA(x)+s x`$ gives a recursion, valid for $`0\le j<m`$,

```math
 V_0=0,\qquad
 V_{j+1}=r\frac{A_{j+1}}{A_j}V_j+s x_{j+1}P_j .
```

Indeed $`T_{j+1}=B_{j+1}P_j`$, and subtracting $`A_{j+1}r^{j+1}`$ gives the displayed recursion. All coefficients and forcing terms are nonnegative, hence so are all $`V_j`$ and $`V'_j`$.

The ratio of adjacent weights improves after the shift. Directly,

```math
 A'_{j+2}A_j-A_{j+1}A'_{j+1}
 =\frac{a(b-a)}{m(m+1)}\ge0 .
```

To see the cancellation, let $`L_j=mb+(a-b)j`$. Then $`mA_j=L_j`$ and $`(m+1)A'_{j+1}=L_j+a`$. The numerator becomes $`(L_{j+1}+a)L_j-L_{j+1}(L_j+a)`$.

It follows inductively that $`V'_{j+1}\ge V_j`$ for every $`0\le j\le m`$. The base is $`V'_1\ge0=V_0`$. For the step, divide the last determinant comparison by $`A'_{j+1}A_j>0`$. The primed recursion starting at $`j+1`$ has at least as large a multiplier as the old one starting at $`j`$, and $`s x'_{j+2}P'_{j+1}\ge s x_{j+1}P_j`$. This proves the induction step.

Finally compare $`U`$ **without** a shift. Since $`A`$ is nonincreasing, $`U'_j\ge U_j`$. Therefore

```math
 S_{m+1}-S_m
 = U'_{m+1}+V'_0+
 \sum_{j=0}^m (U'_j-U_j)+
 \sum_{j=0}^m (V'_{j+1}-V_j)>0
```

because $`U'_{m+1}=a r^{m+1}>0`$. This completes all cases. Positivity of both sums and of $`b`$ turns the strict increase into the claimed strict decrease. $`\square`$

All ranges include the case $`m=1`$. No strictly positive selection advantage is needed anywhere. In particular $`w=0`$ gives equal unit fitnesses, so the original product formula gives $`1/N`$. The comparison concerns one fixed game and selection intensity across the two sizes.
