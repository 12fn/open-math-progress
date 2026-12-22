# Entry and multiplicity for two divisible chores

## Statements

The source is Bogomolnaia, Moulin, Sandomirskiy and Yanovskaia, [*Dividing bads under additive utilities*](https://d-nb.info/1171982321/34). Its Definition 2 counts disutility profiles, and its Definition 4 defines the competitive rule with equal incomes. At the end of §6 the authors conjecture that no single-valued competitive selection is population monotonic. The introduction of the paper already asserts this, without proof. In §5, after Theorem 1, they ask how often the rule is multivalued under a simple random model. The exact quotations are in [README.md](README.md#exact-statements).

Throughout, $`F^c(Q)`$ is the set of competitive disutility profiles of the problem $`Q`$. There is one unit of each chore.

**Theorem 1.** Even with two unit chores and strictly positive costs, there is no way to choose one competitive profile at every population so that an entrant weakly reduces every incumbent's disutility. One entry, from three people to four, is enough, and the competitive profile can be unique before and after. The same example rules out random selections with the comparison made in expectation.

**Theorem 2.** Suppose there are two unit chores and $`n\ge 2`$ agents with positive cost rows $`(a_i,b_i)`$. Suppose the variables $`U_i=a_i/(a_i+b_i)`$ are independent uniform on $`(0,1)`$. This includes independent exponential entries of a common positive rate. The rate only needs to be common within each row. Write $`M=|F^c(Q)|`$. Then

```math
 \Pr(M=2j-1)=\frac{n!\,j}{(n-j)!\,n^{j+1}},\qquad 1\le j\le n.
```

These are all the possibilities up to null events. In particular $`\Pr(M>1)=1-1/n`$. The same formula works for the natural one-agent extension. For arbitrary i.i.d. atomless normalized costs a finite recursion below gives the law for every $`n`$.

## 1. Demand and counting profiles

Let the agents have positive cost rows $`(a_i,b_i)`$. Write $`r_i=a_i/b_i`$, so $`U_i=r_i/(1+r_i)`$. Divide each row by $`b_i`$. This divides that agent's disutility by the same positive number at every population in which they appear. It preserves both welfare comparisons and the number of distinct profiles.

For prices $`(t,q)`$ with $`t+q=n`$, demand minimizes $`r_i x+y`$ over $`x,y\ge 0`$ subject to $`tx+qy\ge 1`$. Both prices must be positive. A zero-priced chore could be dropped at a strict improvement by anyone assigned a positive amount of it, contradicting clearing. Each agent earns exactly one since a bundle with greater earnings can be scaled down. Thus disutility at these prices is

```math
 d_i(t)=\min\{r_i/t,1/(n-t)\}.
```

Indeed these are the two costs of earning one on a single chore. A mixture has the corresponding weighted average cost, with earnings as weights. The first chore is strictly preferred for earnings exactly when $`nU_i<t`$. Agent $`i`$'s earnings on it must then equal one, must be zero for $`nU_i>t`$, and may range over $`[0,1]`$ at equality. Consequently

```math
 t\text{ clears}\quad\Longleftrightarrow\quad
 \#\{i:nU_i<t\}\ \le t\le\ \#\{i:nU_i\le t\}.                 \tag{1}
```

For sufficiency, distribute the residual first-chore earnings among indifferent agents within their capacities, completing each agent's earnings to one on the second chore. Dividing the respective earnings by the two prices gives nonnegative quantities summing to one on each chore. This derives the needed form of the paper's Lemma 6 directly.

At a clearing price some agent earns on chore one, so an agent with minimal ratio $`r_*`$ satisfies $`r_*/t\le 1/q`$. Fix any such minimum-ratio agent. Their disutility is $`r_*/t`$ at every clearing price, strictly decreasing in $`t`$. Thus different clearing prices yield different profiles, and a price yields just one profile even when quantities are ambiguous.

## 2. One person joins

**Proof of Theorem 1.** Take three agents with cost rows

- B = (7,13),
- C = D = (12,13).

Then $`U_B=7/20`$ and $`U_C=U_D=12/25`$.

**Before entry.** Here $`n=3`$, and the thresholds $`3U_i`$ are $`21/20`$ for B and $`36/25`$ for both C and D. We go through all prices $`t`$ with $`0<t<3`$ and test (1).

| Price of chore one | Thresholds below it | Thresholds at most equal to it | Does (1) hold? |
|---|---|---|---|
| $`t<21/20`$ | 0 | 0 | no, since $`t>0`$ |
| $`t=21/20`$ | 0 | 1 | no, since $`t>1`$ |
| $`21/20<t<36/25`$ | 1 | 1 | no, since $`t>1`$ |
| $`t=36/25`$ | 1 | 3 | yes |
| $`36/25<t<3`$ | 3 | 3 | no, since $`t<3`$ |

So the only competitive prices are $`(36/25,39/25)`$. B's threshold is below $`36/25`$, so B earns everything on chore one. B's disutility is $`7/(36/25)=175/36`$.

**After entry.** Add A = (7,13). Now $`n=4`$, and the thresholds $`4U_i`$ are $`7/5`$ for A and B and $`48/25`$ for C and D.

| Price of chore one | Thresholds below it | Thresholds at most equal to it | Does (1) hold? |
|---|---|---|---|
| $`t<7/5`$ | 0 | 0 | no, since $`t>0`$ |
| $`t=7/5`$ | 0 | 2 | yes |
| $`7/5<t<48/25`$ | 2 | 2 | no, since $`t<2`$ |
| $`t=48/25`$ | 2 | 4 | no, since $`t<2`$ |
| $`48/25<t<4`$ | 4 | 4 | no, since $`t<4`$ |

So the only competitive prices are $`(7/5,13/5)`$. For B the two chores now cost the same per unit earned, $`7/(7/5)=13/(13/5)=5`$. B's disutility is 5, whatever mix B does.

**Conclusion.** By section 1 a price gives just one profile, so the competitive profile is unique before and after. Every selection must therefore pick these two profiles, and

```math
 \frac{175}{36}<\frac{180}{36}=5 .
```

B is worse off after A joins. A lottery over competitive profiles has only one profile to draw in each market, so B's expected disutility rises by the same amount. This proves Theorem 1.

**Divisions that realize these outcomes.** Before entry, B does $`25/36`$ of chore one, and C and D each do $`11/72`$ of chore one and $`1/2`$ of chore two. After entry, A and B each do $`1/2`$ of chore one and $`3/26`$ of chore two, and C and D each do $`5/13`$ of chore two. In both cases each chore is done exactly once and everybody earns 1.

**Different ratios.** A and B need not be alike. Take the rows (35,65), (48,52), (60,40), joined by (30,70).

- Before entry the thresholds are $`21/20,\ 36/25,\ 9/5`$. The same test leaves only $`t=36/25`$. The first agent's disutility is $`35/(36/25)=875/36`$.
- After entry the thresholds are $`6/5,\ 7/5,\ 48/25,\ 12/5`$. The test leaves only $`t=7/5`$. The same agent's disutility is $`35/(7/5)=25>875/36`$.

At both prices the inequalities in (1) are strict, no other threshold satisfies (1), no whole number does, and none of these thresholds is a whole number. These conditions survive small changes of the costs. So the failure occurs on an open set of cost tables.

## 3. A walk determined by the normalized costs

For independent exponential entries of rate $`\lambda>0`$, set $`a=su,b=s(1-u)`$. The absolute Jacobian is $`s`$, so the density in $`(s,u)`$ on $`s>0,0<u<1`$ is $`\lambda^2 s e^{-\lambda s}`$. Its integral over $`s`$ equals one for each $`u`$. Independence across rows gives independent uniforms.

For the moment only assume independent atomless $`U_i`$. Almost surely no pair ties and none hits any of the finitely many grid points $`k/n`$. Bin the observations in increasing order of the intervals $`((k-1)/n,k/n)`$, and let $`S_k`$ be the number in the first $`k`$ bins, with $`S_0=0`$. Put $`W_k=S_k-k`$. An interior integer $`k`$ clears iff $`W_k=0`$. For noninteger prices only the threshold of rank $`k`$ can clear in $`(k-1,k)`$. It does so iff that rank falls in bin $`k`$, or

```math
 S_{k-1}< k\le S_k
 \quad\Longleftrightarrow\quad W_{k-1}\le0\le W_k.            \tag{2}
```

This gives precisely one strict split in that bin when (2) holds, regardless of the bin's occupancy.

Let $`J=\#\{k:1\le k\le n, W_k=0\}`$, including the compulsory final return. Since the walk drops by at most one per step, $`W_{k-1}>0`$ implies $`W_k\ge0`$. Hence the indicator in (2) equals

```math
 \mathbf 1_{W_k\ge0}-\mathbf 1_{W_{k-1}>0}.
```

Summing between any two consecutive zeros, starting with time zero, gives exactly one, even for a single step. There are $`J`$ splits and $`J-1`$ cuts. The profile argument in §1 now gives the pointwise identity

```math
 M=2J-1.                                                     \tag{3}
```

## 4. Counting the returns

In the uniform case the $`n^n`$ assignments of labelled agents to numbered bins are equiprobable. Take the empty assignment to have weight one. Let $`f_m`$ count assignments of $`m`$ labels to $`m`$ bins whose first positive return is at $`m`$, and set

```math
 B(z)=1+\sum_{n\ge1} n^n z^n/n!,\qquad
 F(z)=\sum_{m\ge1} f_m z^m/m!.
```

A block of $`m`$ bins between successive returns contains exactly $`m`$ labels. Subtracting the preceding return time from both the bin index and the cumulative count gives a first-return block. Conversely any ordered sequence of such blocks on disjoint label sets concatenates uniquely. For block lengths $`m_1,\ldots,m_j`$ summing to $`n`$, the labels can be distributed in $`n!/\prod m_i!`$ ways. Thus assignments with $`J=j`$ number $`n![z^n]F^j`$, and $`B=1+FB`$ as formal series over the rationals.

Let $`T`$ be the unique zero-constant solution of $`T=z e^T`$ (coefficients are determined successively). For completeness, for $`n,j\ge1`$,

```math
 n[z^n]T^j=j[z^{n-1}]T^{j-1}T'
 =j[u^{n-j}]e^{nu}.
```

Indeed, extract the coefficient of $`z^{-1}`$ in $`T^{j-1}T'/z^n=T^{j-1-n}e^{nT}T'`$. Substitution preserves this coefficient for any Laurent series $`H(T)T'`$ with finite principal part. For a monomial $`T^lT'`$ with $`l\ne-1`$ it is zero by formal differentiation of $`T^{l+1}/(l+1)`$. For $`l=-1`$, writing $`T=zV`$ with $`V(0)=1`$ gives $`T'/T=1/z+V'/V`$. This proves the required Lagrange inversion identity.

For $`j=1`$ this gives $`[z^n]T=n^{n-1}/n!`$. Differentiating the defining equation yields $`zT'=T/(1-T)`$, so

```math
 B=1+zT'=1/(1-T),\qquad F=1-1/B=T.
```

For $`1\le j\le n`$, division by $`n^n`$ and (3) now give

```math
 \Pr(M=2j-1)=\frac{n!}{n^n}\frac{j}{n}\frac{n^{n-j}}{(n-j)!}
 =\frac{n!j}{(n-j)!\,n^{j+1}}.
```

The unique-profile probability is the term $`j=1`$. This proves Theorem 2 in the uniform case.

The law of $`J`$ is not new. It is the exact law of the number of times the empirical distribution function of a uniform sample meets the diagonal (Csáki and Tusnády 1972), and also of the number of cyclic points of a random map (Harris 1960, [A066324](https://oeis.org/A066324), [A243203](https://oeis.org/A243203)). The derivation above is included for completeness. The contribution here is (3). References are in [PRIOR_WORK.md](PRIOR_WORK.md).

**The average.** Put $`q_j=n!/((n-j)!\,n^j)`$ for $`1\le j\le n`$ and $`q_{n+1}=0`$. Then

```math
 q_j-q_{j+1}=\frac{n!}{(n-j)!\,n^{j+1}}\bigl(n-(n-j)\bigr)=\Pr(J=j),
```

so $`\Pr(J\ge j)=q_j`$. The mean of $`J`$ is $`Q(n)=\sum_{j=1}^n q_j`$, known as Ramanujan's function, and the mean of $`M`$ is $`2Q(n)-1`$. Since $`Q(n)\sim\sqrt{\pi n/2}`$, the mean of $`M`$ grows like $`\sqrt{2\pi n}`$.

## 5. General bin probabilities

For i.i.d. atomless normalized costs take $`p_k=\Pr((k-1)/n<U_i<k/n)`$. Start with $`D_0(0,0)=1`$, all other entries zero. At each $`k=1,\dots,n`$ start a fresh zero table and for every previous entry add

```math
 D_k(s+h,j+\mathbf1_{s+h=k})\ \mathrel{+}=\
 D_{k-1}(s,j)\binom{n-s}{h}p_k^h,\qquad 0\le h\le n-s.
```

Use $`0^0=1`$. Each entry sums weights of partial assignments of $`s`$ labels into the bins processed so far with $`j`$ positive returns, leaving the remaining labels unassigned and unweighted. Choosing the next $`h`$ labels and multiplying by their probability factors proves the update by induction. At the end $`D_n(n,j)=\Pr(M=2j-1)`$ by (3). No continuous density is required. With atoms, ties or grid hits may have positive probability and the derivation of (3) need no longer apply.
