# Kinds of distances where 3/2 is enough

The notation is that of [proof.md](proof.md), sections 1 and 2. In short: $`i\prec j`$ means that the pair is inverted and $`i`$ comes first in the reference order. $`b_i`$ is the cost of the inverted pairs above $`i`$ minus the cost of those below $`i`$. $`R=\sum|b_i|=2P`$ with $`P=\sum b_i^+`$.

| Section | Distances | Result |
|---|---|---|
| 2 | ultrametrics, with item masses | $`K\le\frac32R`$, and 3/2 is the least constant for this class |
| 3 | points on a line, with item masses | $`K\le\frac32R`$, and 3/2 is the least constant for this class |
| 3 | effective resistances of networks with nonnegative curvature | $`K\le\frac32R`$, and 3/2 is the least constant for the class as a whole, not for each network |
| 4 | zero within a class, one between classes | $`K\le R+\frac12R_0\le\frac32R`$, and 3/2 is the least constant for this class |
| 5 | largest distance at most twice the smallest | $`K\le\frac32R`$, a routine consequence of the Diaconis–Graham inequality. We do not know the least constant |
| 6 | any metric, but only some permutations | $`K\le\frac32R`$ for complete reversals and other balanced block orders |
| 7 | star metrics whose items split into two special kinds | $`K\le\frac32R`$, and 3/2 cannot be lowered. **General stars stay open** |

**Why 3/2 cannot be lowered** in sections 2, 3 and 4. In the example of [proof.md, section 8](proof.md#8-the-lower-bound-32) the largest distance in every triple occurs twice, so it is an ultrametric. Divide all its distances by $`h`$ and let $`h\to\infty`$. In the limit, items of the same parity have distance zero and others distance one. This is a zero/one cost, and also the distance of two groups of points at two places on a line. The ratio is $`\frac{3m+1}{2m+2}`$, which tends to $`\frac32`$. For different points on the line, move them a little and use continuity. The value 3/2 is approached by these examples and not attained by them.

**Why one cannot simply add up layers.** An ultrametric or a line metric is a sum of simpler zero/one costs. $`K`$ adds up over such layers, but $`R`$ does not, since gains and losses from different layers can cancel. $`R`$ is only at most the sum of the layer values, which is the wrong direction. Take a line with points 0, 10, 10, 10, 10, 10, 20 in this order and new ranks 7, 5, 4, 3, 2, 6, 1. Then $`K=120`$ and $`R=140`$, but the values of $`R`$ for the two layers add up to 240.

## 1. A sufficient condition

Let $`C`$ be a symmetric matrix of costs $`C_{ij}\ge0`$ with zero diagonal, item masses already included. Consider this property, for all real vectors $`u`$ and all $`j`$:

```math
(Cu)_j=0\quad\Longrightarrow\quad\sum_{i:\,(Cu)_i>0}C_{ji}u_i\le0. \qquad\text{(S)}
```

**Theorem.** If $`C`$ has property (S), then $`K\le\frac32R`$ for every permutation.

*Proof, part 1: fractional charging.* Let $`x_i`$ and $`y_i`$ be the positions of $`i`$ in the old and in the new list. Let $`P(t)`$ and $`Q(t)`$ be the vectors that show which items are in the first $`t`$ places of the old and of the new list. Between whole numbers interpolate linearly, so item $`j`$ is read gradually while $`t`$ runs from $`x_j-1`$ to $`x_j`$. Put

```math
A_i(t)=(CP(t))_i,\qquad B_i(t)=(CQ(t))_i,\qquad b_i=B_i(y_i)-A_i(x_i).
```

Write $`[v]_0^c=\min(c,\max(0,v))`$. For $`i\ne j`$ and $`c=C_{ij}`$ let

```math
h_{ij}=[A_i(x_j)-B_i(y_i)]_0^c,\qquad g_{ij}=[B_j(y_i)-A_j(x_j)]_0^c .
```

Take an inverted pair with $`x_i<x_j`$ and $`y_j<y_i`$. Let $`i`$ pay $`c-h_{ij}`$. This is the length of the part of the interval $`[A_i(x_j-1),A_i(x_j)]`$ that lies below $`B_i(y_i)`$. For different $`j`$ these intervals do not overlap, and all lie above $`A_i(x_i)`$. So $`i`$ pays at most $`b_i^+`$ in total. With old and new exchanged, let $`j`$ pay $`c-g_{ij}`$, in total at most $`(-b_j)^+`$. What is left of $`c`$ is at most $`(h_{ij}+g_{ij}-c)^+\le h_{ij}g_{ij}/c`$, because $`(c-h_{ij})(c-g_{ij})\ge0`$. Hence, for every cost matrix,

```math
K\le R+\sum_{i\ne j,\ C_{ij}>0}\frac{h_{ij}\,g_{ij}}{C_{ij}}. \qquad\text{(9)}
```

*Part 2: one old position.* Fix $`j`$ and $`t`$ with $`x_j-1<t<x_j`$, and put $`p=P(t)`$. By continuity there is $`v`$ with $`B_j(v)=A_j(x_j)`$. Put $`q=Q(v)`$. Then $`g_{ij}=C_{ij}(1-q_i)`$ for all $`i`$, because $`B_j`$ grows with slope $`C_{ij}`$ while $`i`$ is read. Let

```math
\mu=p-q,\qquad F=C\mu,\qquad\eta_i=1\ \text{if}\ A_i(t)>B_i(y_i),\ \text{and}\ \eta_i=0\ \text{otherwise}.
```

Since $`C_{jj}=0`$, we have $`A_j(t)=A_j(x_j)`$, and so $`F_j=0`$. For $`i\ne j`$ the number $`p_i`$ is 0 or 1.

* If $`\mu_i>0`$ then $`q_i<1`$, so $`v<y_i`$ and $`B_i(v)\le B_i(y_i)`$. Thus $`\eta_i=1`$ implies $`F_i=A_i(t)-B_i(v)>0`$.
* If $`\mu_i<0`$ then $`q_i>0`$, so $`v>y_i-1`$. Since $`B_i`$ is constant while $`i`$ itself is read, $`B_i(v)\ge B_i(y_i)`$. Thus $`F_i>0`$ implies $`\eta_i=1`$.

Both cases and (S) for $`u=\mu`$ give

```math
\sum_iC_{ji}\eta_i\mu_i\le\sum_{i:\,F_i>0}C_{ji}\mu_i\le0,\qquad\text{so}\qquad\sum_iC_{ji}\eta_i(1-q_i)\le\sum_iC_{ji}\eta_i(1-p_i).
```

*Part 3: summing up.* Integrate over $`t`$ from $`x_j-1`$ to $`x_j`$. The integral of $`C_{ji}\eta_i`$ is $`h_{ij}`$, as $`A_i`$ has slope $`C_{ij}`$ there. So the left side becomes $`\sum_ih_{ij}g_{ij}/C_{ij}`$. On the right only items $`i`$ with $`x_i>x_j`$ remain. Sum over $`j`$:

```math
\sum_{i\ne j,\ C_{ij}>0}\frac{h_{ij}g_{ij}}{C_{ij}}\le\sum_i\sum_{j:\,x_j<x_i}h_{ij}=\sum_i\big(A_i(x_i)-B_i(y_i)\big)^+=\frac R2 .
```

The middle equality cuts the interval $`[0,A_i(x_i)]`$ into its pieces for the items before $`i`$. With (9) this proves the theorem. ∎

**Three rules for property (S).**

* *Masses.* If $`D`$ has (S), so has $`C_{ij}=m_im_jD_{ij}`$ for all $`m_i\ge0`$. For $`m_j>0`$ apply (S) for $`D`$ to the vector $`(m_iu_i)`$ and multiply by $`m_j`$. For $`m_j=0`$ all terms are zero.
* *Fewer items.* If $`C`$ has (S), so has every submatrix with the same rows and columns. Extend $`u`$ by zero.
* *Repeated items.* If items are repeated, with the same distances and distance zero from each other, (S) still holds. Add the entries of $`u`$ that belong to copies of the same item.

**Inverse sign criterion.** Suppose that $`C`$ is invertible and that all entries of $`H=C^{-1}`$ off the diagonal are nonnegative. Then (S) holds.

*Proof.* Let $`F=Cu`$ with $`F_j=0`$, and let $`F^+`$ be the vector of positive parts. If $`F_i>0`$, then $`(HF^+)_i\ge(HF)_i=u_i`$. If $`F_i\le0`$, then $`(HF^+)_i\ge0`$. So the sum in (S) is at most $`(CHF^+)_j=F_j^+=0`$. ∎

## 2. Ultrametrics

An *ultrametric* satisfies $`D(i,k)\le\max(D(i,j),D(j,k))`$. An example is the height at which two items meet in a classification tree. Distance zero between different items is allowed here.

**Theorem.** For ultrametrics and nonnegative item masses, $`K\le\frac32R`$. No smaller constant works for all of them.

*Proof.* By the rule for masses it is enough to show (S) for $`D`$. Let $`(Du)_j=0`$. For $`r\ge0`$ put

```math
D_r(i,k)=\max(r,D(i,k)),\quad F_r=D_ru,\quad\Lambda(r)=\sum_{i:\,F_r(i)>0}\big(D_r(i,j)\,u_i-\epsilon_iF_r(i)\big),
```

where $`\epsilon_j=1`$ and $`\epsilon_i=0`$ for $`i\ne j`$. Note that $`D_r(i,i)=r`$. Since $`F_0(j)=0`$, the sum in (S) is $`\Lambda(0)`$. We show that $`\Lambda`$ does not decrease when $`r`$ moves through the finitely many distances, zero included.

Let $`r<t`$ be neighbours among these values. Having distance at most $`r`$ is an equivalence relation. Let $`B`$ be one of its classes. The rows of $`D_r`$ for $`i\in B`$ agree, and so do those of $`D_t`$. For $`i\in B`$ write

```math
w=D_r(i,j),\qquad f=F_r(i),\qquad\sigma=\sum_{k\in B}u_k,\qquad\epsilon=1\ \text{if}\ j\in B,\ \text{else}\ 0 .
```

The class contributes $`w\sigma-\epsilon f`$ to $`\Lambda(r)`$ if $`f>0`$, and zero otherwise. When $`r`$ is replaced by $`t`$, only distances inside $`B`$ change, so $`w`$ becomes $`w+(t-r)\epsilon`$ and $`f`$ becomes $`f+(t-r)\sigma`$. The expression $`w\sigma-\epsilon f`$ stays the same. Two things can happen.

* The term is switched on. Then $`f\le0`$ and $`\sigma>0`$, so the new term is nonnegative.
* The term is switched off. Then $`f>0`$ and $`\sigma<0`$, so the lost term was at most zero.

So $`\Lambda(0)\le\Lambda(r)`$ for the largest distance $`r`$. There the matrix $`D_r`$ is constant. If $`F_r>0`$, then $`\Lambda(r)=\sum_iru_i-F_r(j)=0`$, and otherwise the sum is empty. ∎

Lean checks this theorem for arbitrary nonnegative masses (`weightedUltraBound`), and also the inverse sign criterion (`matrixBound`). The first property is stated there with sums instead of integrals.

That inverses of ultrametric-type matrices have a fixed sign pattern off the diagonal is a known subject, see [PRIOR_WORK.md](PRIOR_WORK.md). What we add is the use for rankings.

## 3. Lines, and resistances of networks

Take a finite connected network on at least two points, with conductances $`c_{ij}\ge0`$. Let $`R_{ij}`$ be the effective resistance between $`i`$ and $`j`$, and put

```math
\tau_i=2-\sum_kc_{ik}R_{ik}.
```

The condition $`\tau_i\ge0`$ for all $`i`$ is *nonnegative resistance curvature* in the sense of [Devriendt and Lambiotte](https://doi.org/10.1088/2632-072X/ac730d), whose curvature is $`\tau_i/2`$.

**Theorem.** If all $`\tau_i\ge0`$, then $`K\le\frac32R`$ for the distances $`R_{ij}`$, with arbitrary nonnegative masses, also for a subset of the points and with several items at one point.

*Proof.* By the three rules and the inverse sign criterion it is enough to look at the inverse of the matrix $`(R_{ij})`$. Let $`\mathcal L`$ be the Laplacian matrix, with $`\mathcal L_{ij}=-c_{ij}`$ off the diagonal and zero row sums. Let $`\Gamma`$ be its pseudoinverse. Then $`R_{ij}=\Gamma_{ii}+\Gamma_{jj}-2\Gamma_{ij}`$. Write $`\mathcal R=(R_{ij})`$ and $`\mathbf1`$ for the vector of ones. Multiplying out gives $`\mathcal R\mathcal L=-2I+\mathbf1\tau^T`$. Apply this to $`\mathbf1`$ to get $`\sum\tau_i=2`$. Transpose it to get $`\mathcal L\mathcal R\tau=-2\tau+2\tau=0`$, so $`\mathcal R\tau=\rho\mathbf1`$ for a number $`\rho`$. If only one $`\tau_i`$ were positive, $`\mathcal R\tau`$ would be zero at $`i`$ and positive elsewhere, which is impossible. So at least two are positive, and $`\rho>0`$. Now direct multiplication confirms

```math
\mathcal R^{-1}=-\tfrac12\mathcal L+\frac{\tau\tau^T}{2\rho},
```

and off the diagonal all entries are nonnegative. ∎

This formula for the inverse is Bapat's (2004). We only use it.

**Examples.** *Points on a line* are a path network whose resistances are the gaps. There $`\tau=1`$ at both ends and $`0`$ in between. So **every line metric, with arbitrary masses, satisfies $`K\le\frac32R`$**. A cycle with $`n`$ equal edges has $`\tau_i=2/n`$ and is covered too. In a tree $`\tau_i=2-\deg(i)`$, so trees with a branching point are **not** covered.

## 4. Zero/one costs: a finer bound

Let the items be divided into classes, or colours. Let a pair cost one if the colours differ and zero otherwise. This is an ultrametric with zero distances, so $`K\le\frac32R`$ is a case of section 2. Here is a little more.

Match the $`k`$-th item of each colour in the old list with the $`k`$-th item of the same colour in the new list. Let $`R_0`$ be the sum over the items of the absolute change of position under this matching.

**Proposition.** $`K\le R+\frac12R_0`$ and $`R_0\le R`$.

*Proof.* Let $`\mathsf P_c(t)`$ and $`\mathsf Q_c(t)`$ count the items of colour $`c`$ among the first $`t`$ places of the old and of the new list. Put $`\Delta_c(t)=\mathsf Q_c(t)-\mathsf P_c(t)`$ and $`H(t)=\frac12\sum_c|\Delta_c(t)|`$. Since $`\sum_c\Delta_c(t)=0`$, the positive values add up to $`H(t)`$, and so do the absolute values of the negative ones.

*$`R_0\le R`$.* At each place $`t`$ the matched pairs of colour $`c`$ that cross from one side to the other are exactly $`|\Delta_c(t)|`$, all in one direction. So $`R_0=2\sum_tH(t)`$. An item of colour $`c`$ in place $`t`$ has prefix cost $`t-\mathsf P_c(t)`$ in the old list and $`t-\mathsf Q_c(t)`$ in the new one. Both do not decrease along the items of colour $`c`$. A matching in order minimizes a sum of absolute differences of two such sequences. In a matched pair the counts $`k`$ cancel, so this minimum is the change of position. The true pairing of items gives $`R`$, which is at least the minimum $`R_0`$.

*Charging.* Take an inverted pair of different colours, $`i`$ first in the old and $`j`$ first in the new list, of colours $`A`$ and $`B`$. Let $`u`$ be the old place of $`j`$ and $`v`$ the new place of $`i`$. Charge the pair to $`i`$ if

```math
u-\mathsf P_A(u)\le v-\mathsf Q_A(v),
```

and otherwise to $`j`$ if $`v-\mathsf Q_B(v)\le u-\mathsf P_B(u)`$. The left side of the first test is the number of items not of colour $`A`$ up to $`j`$ in the old list. For fixed $`i`$ these numbers are different whole numbers, larger than the old prefix cost of $`i`$ and at most the new one. So $`i`$ receives at most $`b_i^+`$ charges in this role, and in the same way $`j`$ receives at most $`(-b_j)^+`$ in the other. Hence at most $`R`$ pairs are charged.

*Uncharged pairs.* Suppose $`u\le v=t`$. The first test fails. There are only $`\Delta_A(t)^+`$ places up to $`t`$ in the old list with an item not of colour $`A`$ whose number exceeds $`t-\mathsf Q_A(t)`$. So at most $`\Delta_A(t)^+`$ uncharged pairs have $`u\le v=t`$, where $`A`$ is the colour in place $`t`$ of the new list. In the same way at most $`(-\Delta_B(t))^+`$ uncharged pairs have $`v\le u=t`$, where $`B`$ is the colour in place $`t`$ of the old list. If $`\Delta_A(t)>0>\Delta_B(t)`$, the case $`u=v=t`$ is counted in both numbers. So the uncharged pairs number at most $`\sum_t\Sigma(t)`$ with

```math
\Sigma(t)=\Delta_A(t)^++(-\Delta_B(t))^+-\chi(t),\qquad\chi(t)=1\ \text{if}\ \Delta_A(t)>0>\Delta_B(t),\ \text{else}\ 0 .
```

Let $`\Phi(t)=\frac14\sum_c\Delta_c(t)^2`$. We claim

```math
\Sigma(t)\le\tfrac12\big(H(t)+H(t-1)\big)+\Phi(t)-\Phi(t-1). \qquad\text{(10)}
```

If $`A=B`$, nothing changes from $`t-1`$ to $`t`$, and $`\Sigma(t)=|\Delta_A(t)|\le H(t)`$, since the values add up to zero. Otherwise put $`x=\Delta_A(t)`$ and $`y=\Delta_B(t)`$. At $`t-1`$ these were $`x-1`$ and $`y+1`$, so $`\Phi(t)-\Phi(t-1)=(x-y-1)/2`$.

* If $`x>0>y`$, then $`H(t-1)=H(t)-1`$ and (10) says $`x-y\le2H(t)`$.
* If $`x\le0\le y`$, then $`H(t-1)=H(t)+1`$ and (10) says $`y-x\le2H(t)`$.
* If $`x>0`$, $`y\ge0`$ or $`x\le0`$, $`y<0`$, then $`H(t-1)=H(t)`$ and (10) says $`|x|+|y|+1\le2H(t)`$. Here $`x`$ and $`y`$ have no opposite signs, so $`1\le|x|+|y|\le H(t)`$.

All three hold. Sum (10) over $`t`$. The terms $`\Phi`$ cancel, as $`\Phi`$ is zero at both ends, and so does $`H`$. So the uncharged pairs number at most $`\sum_tH(t)=\frac12R_0`$. ∎

## 5. Distances within a factor of two

**Proposition.** Suppose there are numbers $`u_i>0`$ with $`u_iu_j\le C_{ij}\le2u_iu_j`$ for all inverted pairs. Then $`K\le\frac32R`$.

This covers every metric whose largest distance is at most twice its smallest one, with arbitrary positive masses. It is a **routine corollary of the Diaconis–Graham inequality** and does not use the triangle inequality. It gives only an upper bound. We do **not** claim that 3/2 is the least constant for this class.

*Proof.* First let the cost be exactly $`u_iu_j`$, and call the two sums $`K_0`$ and $`R_0`$. By [Diaconis and Graham](https://doi.org/10.1111/j.2517-6161.1977.tb01624.x), $`K_0\le R_0`$ for $`u=1`$. For whole numbers $`u_i`$ replace items by blocks of copies, and pass to all $`u_i>0`$ by scaling and continuity. For these costs, $`b_i/u_i`$ is the total $`u`$ above $`i`$ minus the total below $`i`$, which decreases strictly along $`\prec`$. So the set $`T`$ of items with $`b_i>0`$ contains everything below its members. The cost $`\Gamma`$ from $`T`$ to its complement is $`\sum_Tb_i=R_0/2`$. All other pairs together cost $`K_0-\Gamma\le R_0-\frac12R_0=\Gamma`$.

Now take the true costs. The other pairs cost at most $`2\Gamma`$, and the pairs from $`T`$ to its complement cost some $`C\ge\Gamma`$. This $`C`$ is the sum of the true $`b_i`$ over $`T`$, so $`C\le\frac12R`$. Hence $`K\le C+2\Gamma\le3C\le\frac32R`$. ∎

## 6. Any metric, special permutations

**Proposition.** Suppose the partial order $`\prec`$ of the inverted pairs consists of three groups $`X,Y,Z`$, possibly empty. Every item of an earlier group is below every item of a later one, and no two items of $`Y`$ are comparable. Let the total masses $`l,m,r`$ of the groups satisfy $`|l-r|\le m`$. Then $`K\le\frac32R`$ for every metric. Inside $`X`$ and $`Z`$ the order is arbitrary.

This includes the **complete reversal** of a list. It also includes the case where a list is cut into blocks, the order of the blocks is reversed, and each block stays as it is. Take the block that contains the middle of the total mass for $`Y`$.

*Proof.* Let $`C(X,Q)`$ be the cost between two groups. By symmetry let $`l\ge r`$. If $`l=0`$ there is no cost. Let $`Q`$ be a later group of mass $`q>0`$. For $`u\prec v`$ in $`X`$ average $`d(u,v)\le d(u,w)+d(v,w)`$ over $`w\in Q`$. Each item of $`X`$ is comparable with a mass of at most $`l`$ inside $`X`$, so the cost inside $`X`$ is at most $`\frac lqC(X,Q)`$. Take $`\frac rl`$ times this bound for $`Q=Z`$ and $`\frac{l-r}l`$ times this bound for $`Q=Y`$, leaving out terms with factor zero. Since $`l-r\le m`$, the cost inside $`X`$ is at most $`C(X,Z)+C(X,Y)`$. In the same way, averaging over $`X`$, the cost inside $`Z`$ is at most $`\frac rlC(X,Z)\le C(X,Z)`$. Altogether

```math
K\le3\,C(X,Z)+2\,C(X,Y)+C(Y,Z).
```

The right side is $`\sum_if_ib_i`$ with $`f=3,1,0`$ on $`X,Y,Z`$. So it is at most $`3P=\frac32R`$. ∎

## 7. An inequality for some star metrics

In a *star metric* every item $`v`$ has a leg $`a_v\ge0`$, and $`d(u,v)=a_u+a_v`$ for $`u\ne v`$. The next theorem is about two weights, $`m_v`$ and $`W_v`$, that need not be related.

Take two linear orders on a finite set, with numbers $`m_v\ge0`$ and $`W_v\ge0`$ for each item. Let $`A_v`$ be the set of items before $`v`$ in the old order and after $`v`$ in the new one. Let $`B_v`$ be the set of items after $`v`$ in the old order and before $`v`$ in the new one. Write $`m(S)`$ and $`W(S)`$ for sums over a set, and

```math
D_v=m(A_v)-m(B_v),\qquad E_v=W(A_v)-W(B_v).
```

**Theorem (two-part star inequality).**

```math
\sum_vW_v\big(m(A_v)+m(B_v)\big)\le\frac32\sum_v\big(m_v|E_v|+W_v|D_v|\big),
```

and 3/2 is the least possible constant.

**What this means for stars.** Let $`m_v`$ be the masses in a star metric and $`W_v=m_va_v`$. Then the left side is $`K`$, and $`R=\sum_vm_v|a_vD_v+E_v|`$. Suppose every item is of one of two kinds: it has leg zero, or it is very light and very far out, so that $`m_v\to0`$ with $`W_v`$ fixed. In this limit the right side is $`\frac32R`$. For general stars the right side can be larger than $`\frac32R`$. So **the theorem does not settle all stars**.

*Reduction to a potential.* By scaling, continuity and copies we may assume that $`m_v=1`$ on a set of $`n`$ items and $`m_v=0`$ elsewhere. (Copies of an item stand in a row in both lists. The weight $`W_v`$ is moved to an extra item without mass next to the copies.) Number the items with $`m=1`$ by their old position $`1,\dots,n`$ and let $`p(i)`$ be the new position. An item $`z`$ without mass sits in a *gap* $`(s,t)`$: it has $`s`$ of these items before it in the old and $`t`$ in the new list. Its sets are

```math
A=\{i\le s:p(i)>t\},\qquad B=\{i>s:p(i)\le t\},\qquad |A|-|B|=s-t .
```

It is enough to find numbers $`\varepsilon_i\in[0,1]`$, for $`i=1,\dots,n`$, such that for every gap some $`e\in\{0,1\}`$ satisfies

```math
\sum_{i\in A}(\varepsilon_i-e)+\sum_{i\in B}(e-\varepsilon_i)\ge\tfrac13\big(|A|+|B|\big). \qquad\text{(11)}
```

Indeed $`|E_i|\ge-(2\varepsilon_i-1)E_i`$ and $`|D_z|\ge(1-2e_z)D_z`$. Add these up. Since $`i\in A_z`$ exactly if $`z\in B_i`$, the item $`z`$ contributes $`W_z`$ times twice the left side of (11).

*Partners.* Call $`i`$ *up* if $`p(i)>i`$ and *down* if $`p(i)<i`$. Its *span* is the interval between $`i`$ and $`p(i)`$. At each cut between $`s`$ and $`s+1`$, as many up items as down items have a span that crosses the cut. We pair them at every cut. Passing position $`s`$, two things happen, one for the item with $`i=s`$ and one for the item with $`p(i)=s`$. An up item starts or a down item ends, and an up item ends or a down item starts. A fixed point changes nothing.

* If one item ends and another of the same kind starts, the new one takes over the partner.
* If both start, they become partners.
* If both end and were partners, nothing more is needed. If both end and were not partners, the two partners they leave behind become partners.

So the partner of an item changes only when the present partner ends. For a down item let $`g=1`$ if it has only one partner in its life and ends strictly before that partner, and $`g=0`$ otherwise. For an up item let $`g=1`$ if it has more than one partner, and $`g=0`$ otherwise. Put

```math
\varepsilon_i=\tfrac23+\tfrac13g_i\ \text{(up)},\qquad\varepsilon_i=\tfrac13g_i\ \text{(down)},\qquad\varepsilon_i=\tfrac13,\ g_i=1\ \text{(fixed)}.
```

*Three facts.*

1. If an up item $`u`$ and a down item $`d`$ are partners, then $`g_u\ge g_d`$. If $`g_d=1`$, then $`d`$ ends strictly before its only partner $`u`$, so $`u`$ gets another partner and $`g_u=1`$. So at every cut the sum of $`g`$ over the crossing up items is at least the sum over the crossing down items.
2. In an interval $`I=\{a+1,\dots,b\}`$, the number of down items with span in $`I`$ and $`g=0`$ is at most the number of up items that end in $`I`$. Such a down item sees a partner end within its span, possibly at the same moment as itself. Every up item has only one partner when it ends, so different down items use different up items.
3. In the same way, the number of up items with span in $`I`$ and $`g=1`$ is at most the number of down items that end in $`I`$.

*Gaps with $`t\le s`$.* Take $`e=0`$, $`d=s-t`$ and $`I=\{t+1,\dots,s\}`$. Split $`A`$ into its up items $`A^+`$ and the rest $`T`$. Items of $`T`$ satisfy $`t<p(i)\le i\le s`$, so $`T`$ consists of the down and fixed items with both positions in $`I`$. All items of $`B`$ are down. Since $`|B|=|A|-d`$, three times (11) says

```math
g(A^+)+(d-|T|)\ge g(B)+\sum_{i\in T}(1-g_i).
```

$`A^+`$ contains all up items that cross the cut at $`t`$, and all of $`B`$ crosses this cut. So $`g(A^+)\ge g(B)`$ by fact 1. There are $`d`$ items with new position in $`I`$. Those outside $`T`$ include all up items that end in $`I`$. So by fact 2, $`d-|T|`$ is at least the number of down items in $`T`$ with $`g=0`$. Fixed items have $`1-g_i=0`$. This proves (11).

*Gaps with $`t>s`$.* Take $`e=1`$, $`d=t-s`$ and $`I=\{s+1,\dots,t\}`$. Now $`B`$ consists of its down items $`B^-`$ and the set $`T'`$ of up and fixed items with both positions in $`I`$, and all items of $`A`$ are up. With $`h=1-g`$, three times (11) follows from

```math
h(B^-)+(d-|T'|)\ge h(A)+\sum_{i\in T'\ \text{up}}g_i .
```

A fixed item in $`T'`$ only helps, since its $`1-\varepsilon=\frac23`$ is more than the $`\frac13`$ used here. $`B^-`$ contains all down items that cross the cut at $`s`$, and all of $`A`$ crosses it. So $`h(B^-)\ge h(A)`$ by fact 1. The $`d`$ items with old position in $`I`$ that are not in $`T'`$ include all down items that end in $`I`$, so fact 3 finishes the proof.

*The constant cannot be lowered.* Take $`n`$ items with $`m=1`$. The first moves to the end and all others move down by one place. Put an item with $`W=1`$ in each gap $`(s,s)`$ for $`1\le s<n`$ and one in the gap $`(n,0)`$. The left side is $`2(n-1)+n=3n-2`$. On the right, $`D=0`$ at the first $`n-1`$ gaps and $`|D|=n`$ at the last. $`|E|=n`$ for the item that moves to the end, and $`E=0`$ for the others. So the sum on the right is $`2n`$, and the ratio $`\frac{3n-2}{2n}`$ tends to $`\frac32`$. ∎

[check_star.py](checks/check_star.py) tests (11) in whole-number arithmetic for all permutations of up to 8 items and 3,000 longer ones. The proof does not depend on this test.
