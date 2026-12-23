# Discounts, and very many detectors: proofs

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** One AI agent (Anthropic Claude) wrote sections 1 to 10. One fresh AI referee (also Claude) read them, found no mathematical error, and asked for [six corrections](audit-opus-discounts/AUDIT.md) to wording and one missing sentence, all applied. Section 11 was found by that referee, read step by step by the AI session that coordinates this project, and derived once more by the session that wrote this page. Neither of these two left a written report. A separate AI session on our other machine then derived sections 1 to 11 again by hand, with its own programs, and found no gap; it is the first written check of section 11. None of it is in Lean.

This page has two independent parts.

* **Part I**, sections 1 to 6: perfect detection with a discount, and with any number of sites. For discounts of at most 1 the problem is known, and a good part of Theorem 1 is due to A. M. Krieger and E. Samuel-Cahn. [Section 1](#the-same-problem-in-the-literature) says which part. We do not claim that Part I is new.
* **Part II**, sections 7 to 11: imperfect detection and very many detectors. It proves half of our Conjecture B for $`M\ge5\cdot10^7`$, and the share of detectors that stand alone when $`P_F=\mu/M`$.

Conjectures B, C and D are our own questions, listed in [CONJECTURES.md](CONJECTURES.md). They are not from the paper of Malik, Martins and Swami. Notation, and references of the form "proof.md 7.3", are those of [proof.md](proof.md).

# Part I. Perfect detection with arbitrary discounts

## 1. Statement

Let $`0<f<1`$, let $`\beta_1,\beta_2,\ldots>0`$ be real, $`M\ge1`$ and $`1\le K\le\infty`$. For a sequence $`v=(v_1,\ldots,v_n)`$ of positive integers with sum $`M`$ and $`n\le K`$ put

```math
S(v)=1+\beta_1(1-f^{v_1})\Bigl[1+\beta_2(1-f^{v_2})\bigl[1+\cdots+\beta_n(1-f^{v_n})\bigr]\Bigr].
```

**Theorem 1.**

* **(i)** Every optimal sequence is nonincreasing, so it is a partition of $`M`$.
* **(ii)** If $`f_1<f_2`$, with the same $`\beta_j`$, every optimal sequence at $`f_2`$ majorizes every optimal sequence at $`f_1`$.
* **(iii)** If $`f`$ is fixed and $`\beta_j<\beta'_j`$ for all $`j\ge2`$, every optimal sequence for $`\beta`$ majorizes every optimal sequence for $`\beta'`$. ($`\beta_1`$ never matters.)

**Corollary 2 (Conjecture D).** Take $`K=\infty`$ and $`\beta_j=\beta`$ for all $`j`$. For every $`\beta>0`$ and $`f_1<f_2`$, every optimal sequence of $`B_n=1+\beta\max_{0\le r<n}(1-f^{n-r})B_r`$ at $`f_2`$ majorizes every one at $`f_1`$. For fixed $`f`$, a larger $`\beta`$ gives a more spread out optimum.

**Corollary 3 (every number of sites).** Let $`P_D=1`$, $`N\ge2`$, $`M\ge1`$ ($`N<M`$ is allowed) and $`0<f_1<f_2<1`$. Every optimal placement of $`M`$ detectors on $`N`$ sites at $`P_F=f_2`$ majorizes every optimal one at $`f_1`$.

*Proof of Corollary 3.* Pad a placement with zeros to $`v_1\ge\dots\ge v_N\ge0`$. A site has $`p_i(y)>0`$ only if all its detectors fire (an empty site always qualifies), and then $`p_i=p_0f^{-v_i}`$. The largest $`p_i`$ belongs to the first fully firing site $`j`$ in this order. Summing over these readings gives $`\prod_{i<j}(1-f^{v_i})`$. So

```math
V(v)=\sum_{j=1}^{N}\ \prod_{i<j}(1-f^{v_i}).
```

This is $`S`$ with $`\beta_j=1`$ and $`K=N-1`$, except that $`v_N`$ does not enter. If $`v_N>0`$, then $`v`$ is a chain in the recursion of section 2 that ends with a positive leftover, and such chains are not optimal. So the optimal placements are exactly the optimal sequences of Theorem 1 with $`K=N-1`$. ∎

For $`N>M`$ this is Theorem 7.1 of [proof.md](proof.md). For $`N=M`$ it is Proposition 1 of [equal-sites.md](equal-sites.md), without the separate argument used there. The case $`N<M`$ is an addition. The 2011 conjecture assumes $`M\le N`$ and says nothing about it.

### The same problem in the literature

With $`\beta_j=1`$ this is the ammunition rationing problem of R. R. Weber (1985). For discounts of at most 1 it is a problem in A. M. Krieger and E. Samuel-Cahn, "Generalized bomber and fighter problems: offline optimal allocation of a discrete asset", *J. Appl. Probab.* 50 (2013), 403–418, [doi:10.1239/jap/1371648949](https://doi.org/10.1239/jap/1371648949). Here is the translation.

**Their problem.** A fighter has $`n`$ missiles and meets $`X`$ enemies one after another. $`X`$ is random with a known law. Before the start the fighter fixes how many missiles $`j_k\ge0`$ to use on enemy $`k`$, with $`j_1+\dots+j_n=n`$. The $`k`$-th enemy is shot down with probability $`1-q^{j_k}`$. A *frail* fighter who misses is shot down itself. The fighter maximises the expected number of enemies shot down. In their formula (4) this is

```math
F(X,J)=\sum_{k=1}^{n}P(X\ge k)\prod_{i\le k}(1-q^{j_i}).
```

**Our value.** Multiplying out gives

```math
S(v)-1=\sum_{k}\beta_1\cdots\beta_k\prod_{i\le k}(1-f^{v_i}).
```

So put $`q=f`$, $`n=M`$ and

```math
P(X\ge k)=\beta_1\beta_2\cdots\beta_k\quad(1\le k\le\min(K,M)),\qquad P(X\ge k)=0\quad\text{beyond}.
```

Then $`F(X,v)=S(v)-1`$ exactly. Four points need a word.

1. *Is this a law?* It is one if and only if the products are at most 1 and do not increase. $`\beta_1`$ only scales $`S-1`$, so we may put $`\beta_1=1`$. What remains is the condition $`\beta_j\le1`$ for $`j\ge2`$. If some such $`\beta_j>1`$, no $`X`$ corresponds to it.
2. *Zeros.* They allow $`j_k=0`$. After a zero every product vanishes, so missiles behind it are wasted, and so are missiles for enemies beyond $`K`$. Moving them to the first enemy is strictly better. So their optimal allocations are our optimal sequences with zeros at the end.
3. *Ties.* They follow one optimal allocation, chosen by a rule: the smallest first part, and so on. Our statements are about all optimal sequences.
4. *Order of the laws.* The chance that $`X`$ stops at $`j-1`$, given that it got there, is $`1-\beta_j`$. So smaller $`\beta_j`$ mean a smaller $`X`$ in the order of their formula (2), the hazard rate order.

**What is theirs, for $`\beta_j\le1`$.**

| Here | There |
|---|---|
| (i), nonincreasing | their interchange argument |
| (2.2) below, more stock means more held back | Theorem 2, for the optimum picked by their rule |
| (iii), larger discount factors mean a more spread out optimum | Corollary 1, for the optimum picked by their rule |

**What we add.** For (i) and (iii): the case of $`\beta_j>1`$, and the statement for every optimal sequence. These are small extensions. For (ii), where the miss probability changes: their paper keeps it fixed, and we found no earlier statement. Part of the older literature was not available to us, so we do not claim that (ii) is new.

The program [check_frail_fighter.py](checks-discounts/check_frail_fighter.py) tests the translation. It computes the expected number from the law of $`X`$, compares it with $`S-1`$ in exact fractions, and finds the two best allocations in their Table 1.

## 2. Recursion

If $`K>M`$ replace $`K`$ by $`M`$; the set of sequences is the same. For $`1\le k\le K+1`$ and $`0\le n\le M`$ let $`V^k_n`$ be the best value from stage $`k`$ on with $`n`$ detectors left:

```math
V^{K+1}_n=1,\qquad V^k_0=1,\qquad V^k_n=1+\beta_k\max_{0\le r<n}(1-f^{\,n-r})V^{k+1}_r\quad(k\le K,\ n\ge1).\qquad\text{(2.1)}
```

At stage $`K`$ the only maximiser is $`r=0`$, so nothing is left over, and $`V^1_M=\max S(v)`$. Let $`A_k(n,f)`$ be the set of maximising $`r`$. Optimal sequences are exactly the chains of maximisers.

*Proof of (i).* Let $`x<y`$ be neighbours at stages $`j,j+1`$, with value $`T`$ after them. Swapping them changes the bracket $`1+\beta_j(1-f^x)\bigl(1+\beta_{j+1}(1-f^y)T\bigr)`$ by $`\beta_j(f^x-f^y)>0`$. The factors before it are positive. ∎

*Monotone.* For $`k\le K`$, $`V^k_n`$ is strictly increasing in $`n`$: $`V^k_1>1=V^k_0`$, and an optimal $`r`$ for $`n\ge1`$ gives a strictly larger value for $`n+1`$.

**(2.2) More stock, more held back.** *If $`r\in A_k(n)`$ and $`r'\in A_k(n+1)`$, then $`r'\ge r`$.* The objective grows from $`n`$ to $`n+1`$ by $`(1-f)f^{\,n-r}V^{k+1}_r`$. This is strictly increasing in $`r`$, because $`V^{k+1}`$ is nondecreasing and $`f^{-r}`$ strictly increasing. By induction the same holds for all $`n<n'`$.

## 3. The key inequality

As in proof.md 7.3 let

```math
h(k)=\frac{kf^k}{1-f^k},\qquad \ell(k)=\log\frac{1-f^{k+1}}{1-f^k},
```

and let $`\mathcal D`$ be the function with $`h(k)-h(k+1)=\mathcal D(\ell(k))`$. Lemma 7.2 of [proof.md](proof.md) does not involve $`\beta`$: $`\mathcal D`$ is positive and strictly concave on $`(0,\infty)`$, tends to 0 at 0 (put $`\mathcal D(0)=0`$), and $`\mathcal D(\ell)/(e^\ell-1)`$ is decreasing.

For fixed $`\beta_j`$ the $`V^k_n`$ are maxima of finitely many polynomials in $`f`$. Outside a finite set of $`f`$ (called *exceptional*) all sequences attaining a given $`V^k_n`$ are the same polynomial. There put

```math
E^k_n=-f\,\frac{d}{df}\log V^k_n,\qquad u^k_n=1-\frac1{V^k_n},\qquad \ell^k_n=\log\frac{V^k_{n+1}}{V^k_n}.
```

From $`V-1=\beta_k(1-f^c)V^{k+1}_{n-c}`$ we get

```math
E^k_n=u^k_n\bigl(h(c)+E^{k+1}_{n-c}\bigr)\ \text{ for every optimal first part }c,\qquad E^k_0=0,\qquad E^{K+1}_n=0.\qquad\text{(3.1)}
```

**$`\beta_k`$ has dropped out of (3.1).** It enters only through $`u`$.

**Lemma 3.** Let $`f`$ be non-exceptional, $`k\le K`$, $`0\le r<M`$, and $`b`$ an optimal first part for $`r+1`$ at stage $`k`$. Then

```math
E^k_r-E^k_{r+1}\le\mathcal D(\ell^k_r)-(u^k_{r+1}-u^k_r)\,h(b).\qquad\text{(3.2)}
```

*Proof.* Downward induction on $`k`$. At level $`K+1`$ both $`E`$ and $`\ell`$ vanish, so $`E_r-E_{r+1}\le\mathcal D(\ell_r)`$ holds as $`0\le0`$. Let $`k\le K`$.

*$`r=0`$.* Then $`b=1`$, and the left side is $`-u_1h(1)`$, while $`\mathcal D>0`$.

*$`r\ge1`$.* Let $`c`$ be an optimal first part for $`r`$, $`u=u^k_r`$ and $`u'=u^k_{r+1}`$; so $`0<u<u'`$. By (2.2), $`b\le c+1`$. By (3.1), with $`E`$ on the right taken at stage $`k+1`$,

```math
E^k_r-E^k_{r+1}=u\bigl[h(c)-h(b)+E_{r-c}-E_{r+1-b}\bigr]-(u'-u)\bigl(h(b)+E_{r+1-b}\bigr).
```

As $`E\ge0`$, the last term is at most $`-(u'-u)h(b)`$. Define $`\ell^*`$ by

```math
e^{\ell^*}=\frac{(1-f^b)V^{k+1}_{r+1-b}}{(1-f^c)V^{k+1}_{r-c}} .
```

By (2.1) this is $`(V^k_{r+1}-1)/(V^k_r-1)`$, where **$`\beta_k`$ cancels**. So $`\ell^*>0`$ and

```math
e^{\ell^k_r}-1=\frac{V^k_{r+1}-V^k_r}{V^k_r}=u\,(e^{\ell^*}-1).
```

As $`u<1`$ and $`\mathcal D(\ell)/(e^\ell-1)`$ decreases, $`u\,\mathcal D(\ell^*)\le\mathcal D(\ell^k_r)`$. It remains to show that the square bracket is at most $`\mathcal D(\ell^*)`$.

*Case $`b=c+1`$.* Then $`\ell^*=\ell(c)`$ and the bracket is $`h(c)-h(c+1)=\mathcal D(\ell^*)`$.

*Case $`b\le c`$.* (Then $`k<K`$, since at stage $`K`$ we have $`b=r+1`$.) Put $`g=c-b`$, $`m_j=\ell(j)`$ and $`\ell_i=\ell^{k+1}_i\ge0`$. By induction and by the definition of $`\mathcal D`$,

```math
E_{r-c}-E_{r+1-b}\le\sum_{i=r-c}^{r-b}\mathcal D(\ell_i)\quad(g+1\text{ terms}),\qquad h(c)-h(b)=-\sum_{j=b}^{c-1}\mathcal D(m_j)\quad(g\text{ terms}),
```

and $`\ell^*=\sum\ell_i-\sum m_j`$. For $`1\le t\le g`$ compare $`c`$ with $`c-t`$ for $`r`$, and $`b`$ with $`b+t`$ for $`r+1`$. Optimality gives ($`\beta_k`$ cancels on both sides)

```math
\ell_{r-c}+\dots+\ell_{r-c+t-1}\le m_{c-t}+\dots+m_{c-1},\qquad \ell_{r-b-t+1}+\dots+\ell_{r-b}\ge m_b+\dots+m_{b+t-1}.
```

$`m_j`$ decreases in $`j`$. So the $`t`$ smallest $`\ell_i`$ have sum at most that of the $`t`$ smallest $`m_j`$, and the $`t`$ largest $`\ell_i`$ have sum at least that of the $`t`$ largest $`m_j`$. The families $`(\ell_i)`$, and $`(m_j)`$ with $`\ell^*`$ added, have $`g+1`$ terms each and equal sums. The first majorizes the second: if the $`t`$ largest terms of the second are all $`m_j`$, use the second statement. If they include $`\ell^*`$, their sum is the total minus the $`g+1-t`$ smallest $`m_j`$, and the first statement applies. $`\mathcal D`$ is concave and continuous on $`[0,\infty)`$, so $`\sum\mathcal D(\ell_i)\le\sum\mathcal D(m_j)+\mathcal D(\ell^*)`$. ∎

## 4. Proof of (ii)

**Claim.** If $`f_1<f_2`$, $`r_1\in A_k(n,f_1)`$ and $`r_2\in A_k(n,f_2)`$, then $`r_2\le r_1`$.

For $`k=K`$ both are 0. Let $`k<K`$, $`f_0\in(0,1)`$, and let $`r<r'`$ both lie in $`A_k(n,f_0)`$. Put $`\ell_i=\ell^{k+1}_i`$ and $`m_i=\ell(n-i-1)`$. With $`G_r=\log\bigl[(1-f^{\,n-r})V^{k+1}_r\bigr]`$,

```math
G_{r'}-G_r=\sum_{i=r}^{r'-1}(\ell_i-m_i)=0\quad\text{at }f_0 .
```

On a short interval to the right of $`f_0`$ all $`V`$ are polynomials, and the optimal parts in (3.2) can be kept constant. The term $`(u_{i+1}-u_i)h(b)`$ has a positive limit because $`k+1\le K`$. So $`f`$ times the right derivative of $`\ell_i`$ is less than $`\mathcal D(\ell_i)`$, and that of $`m_i`$ is $`\mathcal D(m_i)`$. Optimality of $`r`$ against $`r+t`$ gives $`\ell_r+\dots+\ell_{r+t-1}\le m_r+\dots+m_{r+t-1}`$, the sum of the $`t`$ smallest $`m_i`$. The totals agree, so $`(\ell_i)`$ majorizes $`(m_i)`$ and $`\sum\mathcal D(\ell_i)\le\sum\mathcal D(m_i)`$. Hence $`G_{r'}-G_r`$ has a strictly negative right derivative at $`f_0`$, and in the same way a strictly negative left derivative. So just to the right of $`f_0`$ only $`\min A_k(n,f_0)`$ can be optimal, and just to the left only $`\max A_k(n,f_0)`$. By compactness of $`[f_1,f_2]`$ the claim follows.

**End of the proof.** Let $`v`$ and $`w`$ be optimal at $`f_1<f_2`$, and let $`s_j`$ and $`t_j`$ be what is left after $`j`$ parts. We show $`t_j\le s_j`$ by induction. If $`t_{j+1}=0`$ there is nothing to prove. Otherwise $`t_j,s_j>0`$ are both at stage $`j+1\le K`$. Take $`r\in A_{j+1}(t_j,f_1)`$. By the claim $`t_{j+1}\le r`$. If $`t_j<s_j`$, then $`r\le s_{j+1}`$ by (2.2). If $`t_j=s_j`$, choose $`r=s_{j+1}`$. So $`w`$ majorizes $`v`$. ∎

## 5. Proof of (iii)

Put $`\beta_j(s)=\beta_j^{1-s}\beta_j'^{\,s}`$, $`q_j=\log(\beta'_j/\beta_j)>0`$ for $`j\ge2`$, and $`F^k_n=\frac{d}{ds}\log V^k_n`$, with one-sided derivatives where branches change. The branches are analytic in $`s`$, so only finitely many $`s`$ are exceptional. Then

```math
F^k_n=u^k_n\bigl(q_k+F^{k+1}_{n-c}\bigr),\qquad F^{K+1}_n=0,\qquad F^k_0=0.
```

For $`2\le k\le K`$, $`F^k_n`$ is strictly increasing in $`n`$, by downward induction on $`k`$. Indeed $`F^k_1=u^k_1q_k>0`$. For $`n\ge1`$ we have $`u^k_{n+1}>u^k_n>0`$, and by (2.2) the amount left does not decrease, so neither does $`F^{k+1}`$. This also holds for one-sided limits.

So for $`k<K`$ and $`r<r'`$ in $`A_k(n)`$, the difference $`\log V^{k+1}_{r'}-\log V^{k+1}_r`$ has a strictly positive one-sided derivative: a larger $`s`$ means a larger amount left. The step from local to global and the final induction are those of section 4 with directions exchanged. ∎

The hypothesis that *all* $`\beta_j`$ with $`j\ge2`$ grow is needed for the statement about every optimal sequence. If only one of them grows, exact examples with ties break it.

## 6. Attempts to break Part I

The program [check_weighted.py](checks-discounts/check_weighted.py) uses exact fractions and lists all partitions. It takes $`\beta`$ from $`10^{-6}`$ to $`10^6`$, 60 random sequences of discounts, $`K`$ from 2 to $`M`$, $`f`$ from 1/1000 to 999/1000, and constructed ties. It tests (3.2) at 76,752 random points with 60 digits. Equality up to rounding occurs when $`b=c+1`$ at tiny increments of $`u`$, never a violation. It compares Corollary 3 with the definition of the model, and tests it for $`M\le14`$ and every $`N\le M+1`$. No failure. Three false variants are caught. One of them replaces $`\mathcal D`$ by $`0.99\,\mathcal D`$, so (3.2) is nearly tight and the test is not empty.

# Part II. One fixed detection rate, and very many detectors

## 7. Statement

**Theorem 4.** Let $`d=P_D=18/25`$, $`M\ge M_0=5\cdot10^7`$ and $`N\ge M`$. Every optimal placement at $`P_F=1/(4\sqrt M)`$ is incomparable, under majorization, with every optimal placement at $`P_F=1/\sqrt M`$.

**Addendum.** There is an open interval $`I`$ around $`18/25`$, not depending on $`M`$, such that for each $`M\ge M_0`$ and all but finitely many $`d\in I`$ there are two values of $`P_F`$ at which the optimal placements are *unique* and incomparable. In particular each transcendental $`d\in I`$ works for every $`M\ge M_0`$ at once.

*Idea.* With $`f=\nu/\sqrt M`$, three false alarms at one site are rare, and the number of sites with two false alarms is of order 1. In the limit the best shares of detectors by site size maximise an explicit concave function. At $`d=0.72`$ and small $`\nu`$ it wants all sites of size 3. At $`\nu=1`$ it wants a mixture of sizes 2, 3 and 4. The mixture has more parts than the threes, but also a positive share of fours.

## 8. Limit function

Let $`p=1-d`$, $`f=\nu/\sqrt M`$ and $`\theta=\nu^2`$. A partition $`v`$ of $`M`$ has shares $`\alpha_s=(\text{detectors at sites of size }s)/M`$. Let $`g_s=\Pr(\mathrm{Bin}(s,d)\ge3)/s`$, $`L_u=\sum_{s\le u}\alpha_s(s-1)/2`$, and

```math
W(\alpha)=\sum_s\alpha_sg_s+\frac{d^2}{\theta}\Bigl[1-\sum_{u\ge2}d\,p^{u-2}e^{-\theta L_u}\Bigr].
```

$`W`$ is concave on $`\alpha\ge0`$. Its derivatives are

```math
W_s=g_s+d^2\,\frac{s-1}2\sum_{u\ge\max(s,2)}d\,p^{u-2}e^{-\theta L_u},
```

and for $`s\ge2`$ (for $`s=1`$ we have $`W_1=0`$)

```math
0\le W_s\le g_s+d^2\,\frac{s-1}2\,p^{s-2}=\frac{\Pr(\mathrm{Bin}(s,d)\ge2)}{s}\le\frac1s .\qquad\text{(8.1)}
```

$`V`$ is the value $`N(1-P_e)`$ of proof.md, section 1. By (1.1) there, an upper bound that allows an empty site is valid for every $`N\ge M`$.

**Lemma 5 (upper bound).** If $`f\le1/10`$ and $`f<d`$, every partition $`v`$ of $`M`$ satisfies $`V(v)/M\le W(\alpha)+e_U`$ with

```math
e_U=\frac{d}{\nu\sqrt M}+\frac{d^2}{\theta}\cdot\frac{pf}{d-f}+\frac{d^2\theta}{M}\Bigl(\frac{3}{2d^3}-\frac1{d^2}\Bigr).
```

*Proof.* Split the maximum over the sites by the number $`X_i`$ of alarms there:

```math
V\le\sum_i\Pr\nolimits_i(X_i\ge3)+\sum_y\max_{X_i=2}p_i(y)+\sum_y\max\bigl(p_0,\max_{X_i\le1}p_i\bigr)(y).
```

*First sum.* It is $`M\sum_s\alpha_sg_s`$.

*Third sum.* $`p_i/p_0=(d/f)^a\bigl((1-d)/(1-f)\bigr)^{s-a}\le d/f`$ for $`a\le1`$, and $`d/f>1`$. So the sum is at most $`d/f=d\sqrt M/\nu`$.

*Second sum.* For $`a=2`$ the ratio is $`(d/f)^2q^{s-2}`$ with $`q=p/(1-f)<1`$, which is largest for the smallest site. Under $`p_0`$ a site of size $`s`$ has exactly two alarms with probability $`x_s=\binom s2f^2(1-f)^{s-2}`$. Let $`\Pi_u`$ be the product of $`1-x_{v_i}`$ over the sites with $`2\le v_i\le u`$, and $`\Pi_1=1`$. Then the sum equals $`(d/f)^2\Phi(q)`$ with

```math
\Phi(q)=\sum_{s\ge2}q^{s-2}(\Pi_{s-1}-\Pi_s),\qquad (d/f)^2=\frac{Md^2}{\theta}.
```

* Since $`\sum(\Pi_{s-1}-\Pi_s)\le1`$ and $`mq^{m-1}\le1/(1-q)`$, we have $`\Phi(q)-\Phi(p)\le(q-p)/(1-q)=pf/(d-f)`$.
* Summation by parts: $`\Phi(p)=1-\sum_{u\ge2}d\,p^{u-2}\Pi_u`$.
* $`x_s\le(sf)^2e^{-(s-2)f}/2\le0.2707\cdot e^{0.2}<1/2`$, so $`1-x\ge e^{-x-x^2}`$. Also $`\sum_{v_i\le u}x_{v_i}\le f^2\sum_{v_i\le u}v_i(v_i-1)/2=\theta L_u`$, and $`\sum_{v_i\le u}x_{v_i}^2\le f^4\sum_{v_i\le u}v_i^2(v_i-1)^2/4\le\theta^2u(u-1)^2/(4M)`$. As $`e^{-a-b}\ge e^{-a}-b`$, this gives $`\Pi_u\ge e^{-\theta L_u}-\theta^2u(u-1)^2/(4M)`$.
* $`\sum_{u\ge2}d\,p^{u-2}\,u(u-1)^2/4=\frac d4\sum_{m\ge0}(m+1)^2(m+2)p^m=\frac d4\bigl(\frac6{d^4}-\frac4{d^3}\bigr)=\frac3{2d^3}-\frac1{d^2}`$.

Collect the terms. ∎

**Lemma 6 (lower bound).** Let $`\alpha`$ be shares on the sizes 2, 3, 4 with sum 1, and $`f\le1/10`$. Some partition $`u`$ of $`M`$ has $`V(u)/M\ge W(\alpha)-e_L`$ with

```math
e_L=2d^2fL_4+\frac{\nu^3}{\sqrt M}\Bigl(\frac{\alpha_3}3+\alpha_4\Bigr)\Bigl(\frac12+\frac9M\Bigr)+\frac3M .
```

*Proof.* Take $`n_s=\lfloor\alpha_sM/s\rfloor`$ sites of size $`s=2,3,4`$, and put the fewer than $`2+3+4=9`$ remaining detectors on single sites. Let $`\alpha'`$ be the realised shares on the sizes 2 to 4. By (8.1) and concavity $`W(\alpha)-W(\alpha')\le\sum_s\frac sM\cdot\frac1s\le3/M`$.

Use this rule. If a site has at least 3 alarms, name one such site. Otherwise name a smallest site with exactly 2 alarms, if there is one. (Any rule gives a lower bound; other readings are dropped.) Given the source at $`i`$, the other sites have independent $`\mathrm{Bin}(v_j,f)`$ alarms. One of them has at least 3 with probability at most $`\eta=\sum_j\binom{v_j}3f^3\le Mf^3(\alpha_3/3+\alpha_4)`$. So the loss against $`\sum_i\Pr_i(X_i\ge3)+(d/f)^2\Phi(q)`$ is at most $`\eta n`$, where $`n\le M/2+9`$ is the number of sites.

$`\Phi`$ is increasing in $`q`$, so $`\Phi(q)\ge\Phi(p)`$. For $`s\le4`$, $`x_s\ge\binom s2f^2(1-2f)`$, so $`\Pi_u\le e^{-\theta L_u(1-2f)}\le e^{-\theta L_u}+2f\theta L_u`$. As $`L_u\le L_4`$, this costs at most $`(d^2/\theta)\,2f\theta L_4`$ after division by $`M`$. ∎

All terms of $`e_U`$ and $`e_L`$ decrease in $`M`$.

## 9. Proof of Theorem 4

For a partition put

```math
T_1=\frac1M\sum_i(v_i-1)^+=\sum_s\alpha_s\frac{s-1}s,\qquad T_3=\frac1M\sum_i(v_i-3)^+=\sum_s\alpha_s\frac{(s-3)^+}s .
```

If $`a`$ majorizes $`b`$, then $`T_1(a)\ge T_1(b)`$ and $`T_3(a)\ge T_3(b)`$, as $`x\mapsto(x-t)^+`$ is convex.

**Claim.** Let $`t_1=651/1000`$, $`t_3=21/2000`$ and $`M\ge M_0`$. Every optimal placement at $`\nu=1/4`$ has $`T_1>t_1`$ and $`T_3<t_3`$. Every optimal placement at $`\nu=1`$ has $`T_1<t_1`$ and $`T_3>t_3`$.

The claim says that neither placement majorizes the other.

By Lemmas 5 and 6 an optimal placement has $`W(\alpha)\ge W(\mathrm{ref})-e_U-e_L`$, where ref is $`\alpha_3=1`$ for $`\nu=1/4`$ and $`(\alpha_2,\alpha_3,\alpha_4)=(0.3095,\,0.4845,\,0.2060)`$ for $`\nu=1`$. So it is enough that shares on the wrong side of a threshold have smaller $`W`$. Let the wrong side be $`\sigma(T-t)\ge0`$ with $`\sigma=\pm1`$. Then for every $`\lambda\ge0`$ and every $`a`$, by concavity and $`\sum\alpha_s=1`$,

```math
W(\alpha)\le W(a)-\sum_sW_s(a)a_s+\max_s\bigl[W_s(a)+\sigma\lambda\tau_s\bigr]-\sigma\lambda t,
```

with $`\tau_s=(s-1)/s`$ or $`(s-3)^+/s`$. For $`s\ge60`$ the bracket is at most $`\lambda+1/60`$ by (8.1), so the maximum is a finite check. The file [fixed_PD_large.json](checks-discounts/certificates/fixed_PD_large.json) gives $`a`$ and $`\lambda`$ in the four cases. Exact enclosures at $`M=M_0`$:

| $`\nu`$ | wrong side | $`W`$ at most | $`W(\mathrm{ref})-e_U-e_L`$ at least |
|---|---|---|---|
| 1/4 | $`T_1\le t_1`$ | 0.264528637 | 0.264566613 |
| 1/4 | $`T_3\ge t_3`$ | 0.263783134 | 0.264566613 |
| 1 | $`T_1\ge t_1`$ | 0.223109142 | 0.223123853 |
| 1 | $`T_3\le t_3`$ | 0.222726013 | 0.223123853 |

The right column grows with $`M`$, and the left one does not depend on $`M`$. Two programs by the author check this: [check_fixed_PD_large.py](checks-discounts/check_fixed_PD_large.py) (rational numbers, enclosed exponentials) and [check_fixed_PD_arb.py](checks-discounts/check_fixed_PD_arb.py) (ball arithmetic). They share no code, but use the same formulas. The referee's own interval program [ref_certificate.py](audit-opus-discounts/ref_certificate.py) gives the same four rows. ∎

The smallest margin is only $`1.5\cdot10^{-5}`$, after error terms of about $`3\cdot10^{-4}`$ have been subtracted. So the proof depends on every constant in Lemmas 5 and 6. The referee derived each of them again and tested both lemmas on the exact value at 648 points.

## 10. Proof of the addendum

The four inequalities are strict at $`M_0`$ and both sides are continuous in $`(d,\nu)`$. So they hold for $`d`$ in an interval $`I`$ and $`\nu`$ in intervals $`J_1,J_2`$ around $`1/4`$ and $`1`$, for all $`M\ge M_0`$. Fix $`M`$. By proof.md, section 2, the triangle has finitely many cells, and on each of them $`V(v)`$ is a polynomial in $`(f,d)`$, for $`v\ne1^M`$ or with an empty site. Here $`1^M`$, which has $`T_1=T_3=0`$, is not optimal: near $`\nu=1/4`$ an optimal placement has $`T_1>t_1`$, and near $`\nu=1`$ it has $`T_3>t_3`$.

**Different partitions have different polynomials on each cell.** Put $`f=0`$ formally in the polynomial of a cell with ratio $`t`$ strictly inside. With no alarms anywhere the empty site is named and contributes 1. Otherwise a term survives only if all alarms are at one site $`i`$ and $`i`$ is named, that is $`a>t(v_i-a)`$ for its number $`a`$ of alarms. So the value is $`1+\sum_ih(v_i)`$ with

```math
h(s)=\sum_{a\ge m}\binom sa d^a(1-d)^{s-a}
```

for some $`1\le m=m(s)\le s`$, since $`a=s`$ always qualifies. As $`h'(s)=s\binom{s-1}{m-1}d^{m-1}(1-d)^{s-m}`$ (derivative in $`d`$), $`h(s)`$ has degree exactly $`s`$ in $`d`$. So $`h(1),h(2),\ldots`$ are linearly independent, and the sum determines how many parts of each size there are.

So for two partitions the difference at $`f=0`$ is a nonzero integer polynomial in $`d`$, with finitely many algebraic roots. For $`d`$ outside these roots all differences are nonzero polynomials in $`f`$. For fixed $`d`$ the ratio $`t(f,d)`$ is strictly increasing in $`f`$, so only finitely many $`f`$ lie on a cell boundary. Then all but finitely many $`\nu`$ in $`J_1`$ and $`J_2`$ give unique optima. ∎

## 11. How many detectors stand alone, at a fixed detection rate

This section was found by the referee of sections 1 to 10. It does not settle Conjecture C, where $`P_D`$ decreases to $`P_F`$.

**Proposition 7.** Fix $`0<d=P_D<1`$ and $`\mu>0`$, and let $`P_F=f=\mu/M`$, $`N\ge M`$. As $`M`$ grows, the share of detectors that stand alone in any optimal placement tends to $`\min(1,(\log2)/\mu)`$.

The constant $`\log2`$ also appears in group testing; see the survey of M. Aldridge, O. Johnson and J. Scarlett, [arXiv:1902.06002](https://arxiv.org/abs/1902.06002). The resemblance is only an analogy.

*Notation.* $`p=1-d`$, $`\alpha_s`$ is the share of detectors at sites of size $`s`$, $`c_u=\alpha_1+\dots+\alpha_u`$, $`k_s=\Pr(\mathrm{Bin}(s,d)\ge2)/s`$ (so $`k_1=0`$ and $`k_2=d^2/2`$), and

```math
W1=\sum_s\alpha_sk_s+\frac d\mu\Bigl[1-\sum_{u\ge1}d\,p^{u-1}e^{-\mu c_u}\Bigr].
```

**Step 1. $`V/M\le W1+O(1/M)`$, uniformly over placements.** Bound $`\max_ip_i`$ by the sum of $`p_i`$ over sites with $`X_i\ge2`$, plus the largest $`p_i`$ with $`X_i=1`$, plus $`p_0`$. The first part gives $`M\sum\alpha_sk_s`$, the last at most 1. For one alarm the ratio is $`(d/f)q^{s-1}`$ with $`q=p/(1-f)`$, largest at the smallest site. Let $`x_s=sf(1-f)^{s-1}`$ and let $`\Pi_u`$ be the product of $`1-x_{v_i}`$ over $`v_i\le u`$. The middle part is, as in Lemma 5,

```math
\frac df\sum_sq^{s-1}(\Pi_{s-1}-\Pi_s)\le\frac df\Bigl[\frac{pf}{d-f}+1-\sum_ud\,p^{u-1}\Pi_u\Bigr].
```

For $`f\le1/10`$, $`x_s\le e^{-1}e^{0.1}<1/2`$, so $`\Pi_u\ge e^{-\mu c_u}-\sum_{v_i\le u}x_{v_i}^2`$, and $`\sum_{v_i\le u}x_{v_i}^2\le f^2uM=\mu^2u/M`$. Divide by $`M`$ and use $`(d/f)/M=d/\mu`$.

**Step 2. For fixed shares on finitely many sizes, some placement has $`V/M\ge W1-O(1/M)`$.** Take floors as in Lemma 6. Name a site with two or more alarms if there is one, else a smallest site with one alarm. Another site has two or more false alarms with probability at most $`\sum_j\binom{v_j}2f^2=O(1/M)`$, and there are at most $`M`$ sites. As $`x_s\ge sf(1-f)^{S-1}`$ for $`s\le S`$, we have $`\Pi_u\le e^{-\mu c_u}+O(1/M)`$.

So the shares of optimal placements satisfy $`W1\to\sup W1`$.

**Step 3. $`W1`$ separates.** Summation by parts gives $`W1=\mathrm{const}+\sum_sF_s(c_s)`$ with

```math
F_s'(y)=k_s-k_{s+1}+d^2p^{s-1}e^{-\mu y},
```

over chains $`0\le c_1\le c_2\le\dots\le1`$ that reach 1. Here $`F_1'(y)=d^2(e^{-\mu y}-\tfrac12)`$. So $`F_1`$ is strictly concave, with its only maximum on $`[0,1]`$ at $`x=\min(1,(\log2)/\mu)`$.

**Step 4. The constraint $`c_1\le c_2`$ costs nothing.** *Lemma:* $`k_n\le\frac d2(1-p^{n-1})`$. Indeed $`g(d)=\frac{nd}2(1-p^{n-1})-\Pr(\mathrm{Bin}(n,d)\ge2)`$ has $`g(0)=0`$ and $`g'(d)=\frac n2\Pr(\mathrm{Bin}(n-1,d)\ge2)\ge0`$.

Take any chain $`(c_s)`$, $`s\ge2`$, and replace it by $`\max(c_s,y)`$, with $`y`$ going from 0 to $`x`$. At $`y`$ the terms being moved are $`s=2,\ldots,j`$ for some $`j`$, and $`e^{-\mu y}\ge1/2`$. So the derivative of the sum is

```math
\sum_{s=2}^{j}F_s'(y)\ge k_2-k_{j+1}+\frac d2(p-p^j)=\frac d2(1-p^j)-k_{j+1}\ge0 .
```

So $`G`$, the supremum of $`\sum_{s\ge2}F_s(c_s)`$ over all chains, is also the supremum over chains with $`c_2\ge x`$. Hence $`\sup W1=\mathrm{const}+F_1(x)+G`$, while every placement has $`W1\le\mathrm{const}+F_1(c_1)+G`$. As $`W1\to\sup W1`$, $`F_1(c_1)\to F_1(x)`$, and so $`c_1\to x`$. ∎

**Tests.** [ref_bounds_and_singles.py](audit-opus-discounts/ref_bounds_and_singles.py) looks for the optimum of the exact value by local search. At $`M=10^7`$ and detection rates 0.3, 0.72 and 0.95 the shares are 1.00000, 0.69315, 0.34657 and 0.13863 for $`\mu=0.5,1,2,5`$, equal to $`\min(1,(\log2)/\mu)`$ in all printed digits. [check_singles.py](checks-discounts/check_singles.py) was written separately and uses no local search. At $`M=10^8`$ it compares the exact value of one placement with the bound of step 1 for all placements, with groups of up to 200, whose share is off by 0.02 or more. In 20 cases the latter are worse.

## 12. What is not proved

* Conjecture B for $`15\le M<5\cdot10^7`$. In this range [proof.md](proof.md) proves only the half for fixed $`P_F`$ at $`M=16`$. (It also proves the statement for fixed $`P_D`$ at $`M=13`$, which is below the range.)
* Conjecture B for fixed $`P_F`$: nothing new here.
* Conjectures A and C.
* Uniqueness of the optimal placements at exactly $`P_D=18/25`$. Theorem 4 covers all of them, however many there are.
