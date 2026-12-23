# Proof

**Who wrote this.** Section 2 and the choice of the instance in section 3 are by the AI agent (Claude) that wrote the first proof. Section 1 (Lemma 0), section 4 (Lemma 1), the theorem in section 5 with its proof, and the three-user example are by the AI referee (Claude). They replace or extend parts of the first proof. The supervising AI session read them by hand, see [SECOND-READING.md](audit-opus/SECOND-READING.md). A second AI referee (Claude) checked them and wrote out the remark on $`a_{ii}=1`$ after the theorem. Some steps were spelled out when this page was put together.

**The problem.** Problem MLSP is stated in the [README](README.md#exact-statement). In words, for $`W=P_{\max}=k_i=1`$: a user with energy $`E`$ and a slot of length $`s`$ can send $`s\log_2(1+\min(1,E/s))`$ bits. Its energy $`E`$ is $`B_i`$ plus $`C_i`$ times its harvesting time. The harvesting time is $`\tau_0`$, plus the lengths of all slots with $`a_{ji}=1`$, plus its own slot. We take $`a_{0i}=1`$ and $`a_{ii}=0`$.

## 1. Weighted tardiness

*Total weighted tardiness:* given jobs with processing times $`p_i`$, weights $`w_i`$ and due dates $`d_i`$, find an order on one machine that minimises $`\sum_iw_i\max(0,c_i-d_i)`$, where $`c_i`$ is the time when job $`i`$ is finished.

**Lemma 0.** Total weighted tardiness on one machine is strongly NP-hard.

*Proof.* Take an instance of 3-PARTITION: positive integers $`x_1,\ldots,x_{3n}`$ with sum $`nb`$ and $`b/4<x_i<b/2`$. Can they be split into $`n`$ sets of sum $`b`$? Make element jobs with $`p=w=x_i`$ and $`d=0`$, and jobs $`E_1,\ldots,E_{n-1}`$ with $`p=1`$, $`w=2`$ and $`d_k=k(b+1)`$.

In a given order, let $`\beta_k`$ be the total size of the elements before $`E_k`$, and $`r_k`$ the number of $`E`$'s up to and including $`E_k`$. So $`E_k`$ is finished at $`\beta_k+r_k`$. The elements contribute

```math
\sum_ix_i^2+\sum_{i<j}x_ix_j+\sum_k(nb-\beta_k).
```

The first two sums, together called $`S_0`$, do not depend on the order. Put $`\theta_k=\max(0,\beta_k+r_k-k(b+1))`$. Then $`\beta_k\le k(b+1)-r_k+\theta_k`$. Since $`\sum_kr_k=\sum_kk`$, the total cost is at least

```math
S_0+\sum_k(nb-kb)-\sum_k\theta_k+2\sum_k\theta_k\;\ge\;K:=S_0+\sum_k(n-k)b.
```

Equality forces $`\theta_k=0`$ and $`\beta_k+r_k=k(b+1)`$ for all $`k`$. The finishing times then increase with $`k`$, so $`r_k=k`$ and $`\beta_k=kb`$: the $`E`$'s cut the elements into $`n`$ consecutive groups of sum $`b`$. Conversely, such a partition attains $`K`$. All numbers are bounded by a polynomial in $`nb`$. ∎

If all weights are 1, the problem is *total tardiness*. It is NP-hard by Du and Leung (1990).

## 2. The shortest slot

Fix one user with whole number $`p\ge1`$, $`D=p`$, rate $`0<C<1`$, a whole number $`0\le d\le Q`$ and $`B=p-C(Q-d+p)>0`$. Suppose the user has harvested for a time $`t`$ before its slot, and let the slot have length $`s=p+u`$. Its energy is

```math
E=p-C(Q-d-t)+Cu.
```

More time and more energy both increase $`s\log_2(1+\min(1,E/s))`$. So the slots that suffice are exactly those above some shortest length. Since the power is at most 1, we always have $`u\ge0`$. Put

```math
g=\max(0,Q-d-t),\qquad a=Cg,\qquad L=\frac1{2\ln2-1}=2.588\ldots
```

**If $`g=0`$,** then $`E\ge p`$ for $`u=0`$, so the shortest slot has $`u=0`$.

**If $`g>0`$ and $`a\le1/60`$,** the shortest slot satisfies

```math
La-7Ca\;\le\;u\;\le\;La+52a^2.\qquad\text{(1)}
```

*Proof.* Define $`z`$ by $`E/s=1-2z`$. Then $`2zs=a+(1-C)u>0`$, and $`z\le1/2`$ because $`E>0`$. The slot suffices if and only if $`s\log_2(2-2z)\ge p`$, that is

```math
u\ln2\ge-s\ln(1-z).\qquad\text{(2)}
```

Put $`m=zs=(a+(1-C)u)/2`$. For $`0\le z\le1/2`$ we have $`z\le-\ln(1-z)\le z+z^2`$. Also $`s\ge1`$.

*Lower bound.* (2) gives $`u\ln2\ge m`$, so $`u(1/L+C)\ge a`$, and $`u\ge La/(1+LC)\ge La-L^2Ca\ge La-7Ca`$, since $`L^2<7`$.

*Upper bound.* Try $`u=La(1+20a)`$. Since $`20a\le1/3`$, we get $`m\le(a+u)/2\le3a`$, so $`2m^2\le20a^2`$, and $`z\le m\le1/20`$. Therefore

```math
2s(z+z^2)\le2(m+m^2)\le a+u+20a^2=\frac uL+u=2u\ln2,
```

and (2) holds. So the shortest slot has $`u\le La+20La^2\le La+52a^2`$, since $`20L<52`$. ∎

The lower bound in (1) holds for *every* slot that suffices, not only for the shortest one, and is trivially true if $`g=0`$.

## 3. The instance

Given positive integers $`p_i,w_i`$ and integers $`d_i\ge0`$, let $`Q=\sum p_i`$ and $`V=\sum w_i`$. We may assume $`0\le d_i\le Q`$, because a larger due date is never missed. Put

```math
e=\frac1{60V^2Q^2},\qquad D_i=p_i,\qquad C_i=ew_i,\qquad B_i=p_i-C_i(Q-d_i+p_i),\qquad W=P_{\max}=k_i=1.
```

Then $`B_i\ge1-2eVQ>0`$. All numbers are fractions whose numerators and denominators are bounded by a polynomial in $`V`$ and $`Q`$. Let $`A=eVQ=1/(60VQ)\le1/60`$. Then $`C_i\le A`$, $`\sum_iC_i=eV\le A`$, and for numbers $`0\le g_i\le Q`$ the products $`a_i=C_ig_i`$ satisfy $`a_i\le A`$ and $`\sum_ia_i\le A`$.

## 4. The length of a schedule is a weighted tardiness

For a choice $`a=(a_{ij})`$ with $`a_{ij}+a_{ji}=1`$, from an order or not, put

```math
q_i=\sum_ja_{ji}p_j,\qquad T_i=\max(0,Q-q_i-d_i),\qquad T(a)=\sum_iw_iT_i.
```

The number $`c_i=Q-q_i`$ is $`p_i`$ plus the total length of the jobs that come *after* $`i`$. So if $`a`$ comes from an order, $`T(a)`$ is the total weighted tardiness of the reversed order. For a general $`a`$ we speak of the *reversed choice*.

**Lemma 1.** The least length $`\ell(a)`$ for the choice $`a`$ satisfies

```math
\bigl|\ell(a)-Q-Le\,T(a)\bigr|\le52A^2<\tfrac12Le.
```

*Upper bound.* Let $`\tau_0=0`$ and $`\tau_i=p_i+u_i`$, where $`u_i`$ is the shortest excess from section 2 for $`t=q_i`$. User $`i`$ has harvested for at least $`q_i`$ before its slot, and more energy never hurts, so this is feasible. By (1) with $`a_i=C_iT_i`$, the length is at most $`Q+L\sum_ia_i+52\sum_ia_i^2\le Q+Le\,T(a)+52A^2`$.

*Lower bound.* Take any feasible point. The power limit gives $`\tau_i=p_i+u_i`$ with $`u_i\ge0`$. Let $`X=\tau_0+\sum_iu_i`$, so the length is $`Q+X`$. We have $`Le\,T(a)\le LA<6A`$. So if $`X>6A`$, we are done.

Otherwise user $`i`$ has harvested for a time $`t_i\le q_i+X`$ before its slot. So $`g_i=\max(0,Q-d_i-t_i)\ge T_i-X`$, and (1) gives $`u_i\ge LC_ig_i-7C_i(C_ig_i)`$. Summing, with $`\sum_iC_i\le A`$ and $`C_i\le A`$,

```math
X\ge Le\,T(a)-LAX-7A^2\ge Le\,T(a)-(6L+7)A^2\ge Le\,T(a)-23A^2.
```

Finally $`A^2/(Le)=eV^2Q^2/L=1/(60L)<1/155`$, and $`52/155<1/2`$. ∎

## 5. The theorem

**Theorem.** (i) With $`a`$ restricted to orders, MLSP is strongly NP-hard. If all users have the same harvesting rate, it is still NP-hard. (ii) With $`a`$ restricted only by $`a_{ij}+a_{ji}=1`$, as in the paper's program, MLSP is strongly NP-hard, even if all users have the same harvesting rate. In both cases $`W=P_{\max}=k_i=1`$, and there is no fully polynomial-time approximation scheme (FPTAS) unless P = NP.

*Proof of (i).* Take an instance of total weighted tardiness with a bound $`K`$, where we may assume $`0\le K\le VQ`$. Every order is the reverse of an order, and $`T(a)`$ is a whole number. By Lemma 1, some order has weighted tardiness at most $`K`$ exactly when some schedule has length at most $`Q+Le(K+\frac12)`$. In fact the lengths leave a gap: they are either at most $`Q+Le(K+\frac{52}{155})`$ or at least $`Q+Le(K+1-\frac{52}{155})`$.

The threshold must be a rational number. Replace $`L`$ by a rational $`L_0`$ with $`|L-L_0|\le1/(100(K+1))`$. This moves the threshold by less than $`e/100`$, which stays inside the gap. $`L_0`$ needs only polynomially many bits, and its numerator and denominator can be taken polynomially bounded in $`K`$. So strong NP-hardness carries over from Lemma 0. If all $`w_i=1`$, then all $`C_i=e`$, and NP-hardness follows from Du and Leung (1990).

*Proof of (ii).* We reduce from this strongly NP-complete problem, which contains 3-PARTITION: can positive integers $`x_1,\ldots,x_m`$ with sum $`S=nb`$ be split into $`n`$ sets of sum $`b`$? We may take $`n`$ odd. Otherwise add one element $`b`$ and one set. Let $`M=S+1`$. The jobs are

* the elements, with $`p=x_i`$ and $`d=(n-1)M+S`$,
* $`n`$ *bins*, with $`p=M`$ and $`d=M+M(n-1)/2+b`$,

and all $`w=1`$, so all harvesting rates are equal. In the reversed choice, job $`i`$ is finished at $`c_i=p_i`$ plus the total length of the jobs that precede it there. We ask whether $`T(a)=0`$ is possible, that is, whether nobody can be late.

*An element is on time exactly when at most $`n-1`$ bins precede it.* With $`n`$ bins, $`c_i\ge nM+x_i>(n-1)M+S`$. With at most $`n-1`$ bins, $`c_i\le(n-1)M+S`$.

*Suppose nobody is late.* A bin preceded by more than $`(n-1)/2`$ bins would be late, since $`M>b`$. The average number of bins that precede a bin is $`(n-1)/2`$. So each bin is preceded by exactly $`(n-1)/2`$ bins, and by elements of total size at most $`b`$. Every element precedes at least one bin. The total size of the elements is $`S=nb`$. So every element precedes exactly one bin, and each bin receives exactly $`b`$. This is a partition.

*Conversely,* let a partition be given. Take a regular tournament on the $`n`$ bins, in which each bin is preceded by exactly $`(n-1)/2`$ others. It exists because $`n`$ is odd. Let each element precede only its own bin, and order the elements arbitrarily. Nobody is late.

By Lemma 1 the least length is below $`Q+\frac12Le`$ exactly in the "yes" case. The threshold is made rational as in (i).

*No FPTAS.* In both reductions the optimum is at most $`Q+1`$, and the "yes" and "no" cases differ by at least $`Le/4`$. This is at least an inverse polynomial in $`V`$ and $`Q`$. An FPTAS with this precision would decide a strongly NP-hard problem, with its numbers written in unary, in polynomial time. ∎

**Remarks.**

* With $`a`$ from an order and equal harvesting rates, we have only ordinary NP-hardness. The statement about an FPTAS then refers to general rates.
* *The theorem also holds if the printed program allows $`a_{ii}=1`$.* A user can then count the harvest of its own slot twice, and it never hurts to do so. Take $`B_i=p_i-C_i(Q-d_i+2p_i)`$, which is at least $`1-3eVQ>0`$. With $`a_{ii}=1`$ the energy in section 2 becomes $`E=p-C(Q-d-t)+2Cu`$, so $`2zs=a+(1-2C)u`$ with $`0\le1-2C\le1`$. The upper bound in (1) is proved as before. For the lower bound, $`u(1/L+2C)\ge a`$ gives $`u\ge La-14Ca`$. In Lemma 1 the number $`6L+7<23`$ becomes $`6L+14<30`$, which is still below 52. Users with $`a_{ii}=0`$ have less energy, so the lower bound holds for them too.
* If $`a_{0i}`$ is also left free, nothing changes: $`a_{0i}=0`$ only takes energy away, and the upper bound in Lemma 1 uses $`\tau_0=0`$.
* We do not claim that the decision problem is in NP. The test involves logarithms.

## 6. The two readings differ

Take $`N=3`$, $`D_i=W=P_{\max}=k_i=1`$, $`C_i=1/4`$, $`B_i=1/2`$.

*Circle.* Let 1 precede 2, 2 precede 3, and 3 precede 1. With $`\tau_0=0`$ and $`\tau_i=P_i=1`$, each user has energy $`\frac12+\frac14(1+1)=1`$. So length 3 is feasible. No slot can be shorter than 1, so 3 is the minimum.

*Order.* If a user starts earlier but still finishes at the same time, it has the same energy and a longer slot, so it still succeeds. So the earliest finishing time is a nondecreasing function of the starting time, and waiting never helps. All users are equal. The first one starts at 0 and needs a slot of length $`s`$ with $`s\log_2(1+(\frac12+\frac s4)/s)=1`$, which gives $`s=1.51547\ldots`$ After that, the energy at the end of a slot of length 1 is more than 1, so the other two slots have length 1. The best order takes $`3.51547\ldots`$
