# Proofs

*AI-generated, read by one AI referee, no human review.* The programs named here are in [checks/](checks/).

ClipAudit is the proposal of R. L. Rivest, [arXiv:1701.08312](https://arxiv.org/abs/1701.08312) (2017). This is mathematics about the constant in its rule. It is not advice on how to audit an election.

## 0. Definitions and the reading of the rule

There are $`n`$ ballots, $`A`$ of them $`+1`$ (for the reported winner) and $`D`$ of them $`-1`$, $`A+D=n`$, drawn in uniformly random order. $`S_t`$ is the sum of the first $`t`$.

* **Even $`n`$:** $`A=D=n/2`$, a tie.
* **Odd $`n`$, the paper's convention:** $`A=D+1`$, so $`S_n=+1`$ (its section 4.1, step 1). A true wrong outcome for odd $`n`$ has $`S_n\le -1`$; see section 4.

For $`b\ge 0`$ let

```math
R_n(b)=P\bigl(S_t\ge b\sqrt t\ \text{for some }1\le t\le n\bigr),
```

let $`R_n^{-}(b)`$ be the same for odd $`n`$ with $`S_n=-1`$, and let $`R_n^{>}(b)`$ be $`R_n(b)`$ with "$`>`$" in place of "$`\ge`$". Write $`Q`$ for the upper normal tail, $`\Phi=1-Q`$, $`Q(z_\alpha)=\alpha`$, and

```math
\beta(n,\alpha)=\min\{b\ge 0: R_n^{>}(b)\le\alpha\},\qquad F(n,\alpha)=0.075\ln n+0.7\,z_\alpha+1 .
```

$`F`$ is formula (7) of the paper.

**Which rule.** The upper bounds are proved for the rule "at least" ($`S_t\ge b\sqrt t`$), which is the stronger statement, because $`R_n^{>}\le R_n`$. So $`R_n(F)\le\alpha`$ gives $`\beta(n,\alpha)\le F`$ for the rule "greater than", and also that with the constant $`F`$ the risk is at most $`\alpha`$ for the rule "at least".

For the rule "at least" the infimum of the constants with risk at most $`\alpha`$ is the same number $`\beta(n,\alpha)`$, but it is not attained when $`\max_t S_t/\sqrt t`$ has an atom there ($`R_n(\beta)>\alpha`$ is possible). There a smallest constant does not exist, and only "every $`b>\beta`$ has risk at most $`\alpha`$" is true.

All failures below are proved for "greater than" at a threshold strictly above $`F`$. So they are failures under both readings.

## 1. First-passage identity

Let $`b\ge 1`$. The first $`t`$ with $`S_t\ge b\sqrt t`$ has $`S_t=s_t`$, a single value. Indeed $`S_{t-1}<b\sqrt{t-1}`$ gives $`S_t<b\sqrt t+1`$, also $`b\sqrt t\le S_t`$, and two integers of the parity of $`t`$ differ by at least 2. (For $`t=1`$: $`S_1=1`$.) A given prefix with $`a`$ ups and $`d`$ downs, $`a+d=t`$, $`a-d=s`$, has probability $`\binom{n-t}{A-a}/\binom nA`$ in the walk without replacement and $`2^{-t}`$ for the fair coin walk. With $`f_t(b)`$ the probability that the fair walk first reaches $`b\sqrt t`$ at time $`t`$,

```math
R_n(b)=\sum_{t\le n} f_t(b)\,g_n(t,s_t),\qquad g_n(t,s)=\frac{2^t\binom{n-t}{A-a}}{\binom nA}.\qquad\text{(1)}
```

The point is that $`f_t`$ does not depend on $`n`$.

## 2. The risk grows with n (even n)

**Theorem A.** For $`b\ge1`$ and even $`n`$: $`R_n(b)\le R_{n+2}(b)`$, and $`R_n(b)\le P(\text{fair walk reaches } b\sqrt t\text{ for some }t\le n)`$. Hence $`\beta(n,\alpha)`$ is nondecreasing in even $`n`$ for $`\alpha<1/2`$.

*Proof.* Let $`N=n+2=2m`$ and $`N'=N-t`$, and suppose the prefix is possible for $`n`$. Then

```math
\frac{g_N}{g_n}=\frac{\binom{N-t}{m-a}}{\binom{N-2-t}{m-1-a}}\cdot\frac{\binom{N-2}{m-1}}{\binom Nm}
=\frac{N'(N'-1)}{(m-a)(m-d)}\cdot\frac{m^2}{N(N-1)}=\frac{N'(N'-1)N}{(N'^2-s^2)(N-1)},
```

because $`4(m-a)(m-d)=N'^2-s^2>0`$ and $`m^2=N^2/4`$. This is at least 1 if and only if $`N'^2N-N'N\ge(N'^2-s^2)(N-1)`$, that is $`s^2(N-1)\ge N'N-N'^2=t(N-t)`$, that is

```math
s^2\ \ge\ t\,\frac{N-t}{N-1}.\qquad\text{(2)}
```

If $`s=s_t\ge b\sqrt t`$ with $`b\ge1`$, then $`s^2\ge t`$, and $`(N-t)/(N-1)\le1`$, so (2) holds. Every term of (1) grows with $`n`$, and new terms ($`t=n+1,n+2`$, or prefixes impossible before) are nonnegative.

For fixed $`(t,s)`$, $`g_n\to1`$ as $`n\to\infty`$, so $`g_n\le1`$, which is the second claim. If $`\alpha<1/2`$ then $`\beta(n,\alpha)\ge1`$: $`S_1=1`$ has probability $`1/2`$ and gives a maximum of at least 1, so for $`b<1`$ the risk is at least $`1/2>\alpha`$. The claims pass to "greater than" by $`R_n^{>}(b)=\lim_{b'\downarrow b}R_n(b')`$ (finitely many values). ∎

So the walk without replacement lies directly below the fair walk, without a factor 2.

The growth with $`n`$ is implicit in Rivest's paper, which advises to "round n up" when $`n`$ is not in its table (sections 3 and 4). We have not found it stated as a result or proved.

## 3. Odd n with last sum +1

**Theorem B.** For $`b>\sqrt2`$ the function $`R_n(b)`$ is nondecreasing in odd $`n`$ and at most the risk of the fair walk up to time $`n`$.

*Proof.* Let $`n=2k+1`$, $`A=k+1`$, $`L=n+2`$, $`L'=L-t`$. In the same way

```math
\frac{g_L}{g_n}=\frac{L'(L'-1)(L+1)}{L\,(L'^2-(s-1)^2)},
```

which is at least 1 if and only if $`L(s-1)^2\ge(L-t)(t+1)`$. It suffices that

```math
(s-1)^2\ge t+1.\qquad\text{(3)}
```

Let $`b>\sqrt2`$ and $`s=s_t\ge b\sqrt t`$, $`s\le t`$, $`s\equiv t`$ modulo 2.

* $`t=1,2`$: $`s=t`$ would need $`t\ge b^2>2`$, impossible.
* $`t=3,4,5`$: $`s>\sqrt{2t}\ge2.44,\ 2.82,\ 3.16`$, so $`s=3,4,5`$ and $`(s-1)^2=4,9,16\ge t+1`$.
* $`t=6`$: $`s>3.46`$, so $`s\ge4`$ and $`9\ge7`$. $`t=7`$: $`s>3.74`$, so $`s\ge5`$ and $`16\ge8`$.
* $`t\ge8`$: $`(s-1)^2>(\sqrt{2t}-1)^2=2t-2\sqrt{2t}+1\ge t+1`$, because $`t\ge2\sqrt{2t}`$.

The limit of $`g_n`$ is again 1. ∎

The condition on $`b`$ is needed. For $`b\le\sqrt2`$ the path $`++`$ gives $`(t,s)=(2,2)`$, where (3) is false, and its weight $`g_n(2,2)=1+1/n`$ falls with $`n`$. At $`b=\sqrt2`$ and the rule "at least", $`R_3,R_5,R_7`$ are $`1/3,\ 3/10,\ 2/7`$.

## 4. A tie is the worst case; invalid ballots and more candidates

**Credit.** That a tie is the worst case, and the step to several candidates, are already stated in the paper of Rivest (sections 4.1 and 6, the latter with credit to Philip B. Stark in footnote 1). For two candidates and no invalid votes it is proved, for a whole class of audits, by Huang, Rivest, Stark, Teague and Vukcevic ([arXiv:2008.08536](https://arxiv.org/abs/2008.08536), Lemma 1), who extend a theorem of Vora ([arXiv:1902.00999](https://arxiv.org/abs/1902.00999), Theorem 2). What is added here is a proof that covers every number of invalid ballots and of ballots for other candidates. It is a corollary of (1).

Let $`v`$ be the number of ballots for A or B, the walk moving only on them. The rule compares $`a-b`$, the votes drawn for A minus those for B, with $`\beta\sqrt{a+b}`$, and only once $`a+b\ge1`$. (For the rule "at least" this must be said, because $`0\ge\beta\sqrt0`$ is true. Without it the rule would accept A as soon as the first ballot drawn is invalid, and Theorem C would be false. The rule in Rivest's equation (3) is strict and is not affected.)

**Theorem C.** Suppose the reported winner A did not win: some B has at least as many votes. Whatever the number $`v\le n`$ of ballots for A or B, and whatever the other ballots are, the probability that the rule with constant $`b\ge1`$ accepts A is at most $`R_n(b)`$. In a contest with several candidates the rule accepts A only if the comparison with that B stops, so the same bound holds.

*Proof.* Skipping the other ballots leaves the ballots for A or B in uniformly random order. If $`v=0`$, no comparison is ever made.

(i) Turning a $`+`$ into a $`-`$ lowers every $`S_t`$ or leaves it, so the risk is nondecreasing in $`S_v`$. The worst case is a tie for even $`v`$ and $`S_v=-1`$ for odd $`v`$.

(ii) Let $`v`$ be odd, $`M=v+1=2m`$. The weight $`g`$ for $`M`$ ballots and a tie, divided by the weight for $`v`$ ballots and $`S_v=-1`$, is

```math
\frac{M-t}{2(m-a)}=\frac{M-t}{M-t-s}\ge1\quad\text{for }s\ge0 .
```

So $`R_v^{-}(b)\le R_{v+1}(b)`$.

(iii) Compare $`v=2k`$ and a tie with $`n=2k+1`$ and $`S_n=+1`$. The ratio of the weights is

```math
\frac{(2k+1-t)(k+1)}{(k+1-a)(2k+1)},
```

which is at least 1 if and only if $`a(2k+1)\ge t(k+1)`$, that is $`s(2k+1)\ge t`$. This is true for $`s\ge1`$. So $`R_{2k}(b)\le R_{2k+1}(b)`$.

Now use Theorem A. For even $`n`$: even $`v`$ gives $`R_v\le R_n`$, and odd $`v`$ gives $`R_v^{-}\le R_{v+1}\le R_n`$. For odd $`n`$: $`v<n`$ reduces to an even number at most $`n-1`$ and then (iii), and $`v=n`$ is (i), since $`S_n=-1`$ is below $`S_n=+1`$. ∎

So $`\beta(n,\alpha)`$ with $`\alpha<1/2`$, computed for a tie with all $`n`$ ballots valid, keeps the risk at most $`\alpha`$, in this model, for every number of invalid ballots. If the rule divides by the square root of the number of all ballots drawn instead of $`\sqrt{a+b}`$, it stops less often, and the bound still holds. If the rule is tested only at some of the times $`t`$ (batches), the accepting event is contained in the one above, so the bound still holds.

## 5. The certified range, n up to 10^6

**Staircase.** Let $`n_1\le n\le n_2`$ have the same parity ($`n_1=n_2`$ is allowed; otherwise all thresholds are at least 1 for even $`n`$ and above $`\sqrt2`$ for odd $`n`$). Take $`\alpha_0=1/2`$ and, given $`\alpha_j`$, a rational $`p_j\le F(n_1,\alpha_j)`$ and a number $`\alpha_{j+1}\ge R_{n_2}(p_j)`$. If $`\alpha_{j+1}<\alpha_j`$, then for every $`\alpha\in[\alpha_{j+1},\alpha_j]`$ we have $`F(n,\alpha)\ge F(n_1,\alpha_j)\ge p_j`$, and Theorems A and B give

```math
R_n(F(n,\alpha))\le R_{n_2}(p_j)\le\alpha_{j+1}\le\alpha .
```

Repeat down to the end of the range. So $`F`$ is needed at $`n_1`$ only and the risk at $`n_2`$ only: $`F`$ increases with $`n`$, and so does $`R_n`$. Every $`\alpha`$ in the range is covered, not only the numbers $`\alpha_j`$.

**First program.** `dpA.cpp` bounds $`R_{n_2}(p_j)`$ from above. It follows the law of $`S_t`$ without replacement from the definition. All quantities are nonnegative, every operation is rounded upward, the comparison $`S_t\ge b\sqrt t`$ is done in 128-bit integers, and mass that falls below about $`-7\sqrt t`$ is counted as risk. `normcert.py` bounds $`z_\alpha`$ from below by interval arithmetic. The certificates are `cert_small` (each $`n\le1000`$) and `cert_mid_0`, `cert_mid_1` (blocks up to $`10^6`$).

**Second program.** `check_cert.py` proves every line again with `progB.py`, which uses (1), the fair walk times $`g`$, in round-to-nearest arithmetic with an a-priori error bound, and `erfc` of mpmath for $`F`$. It also compares the two risks.

Every 256 steps `progB.py` drops the states below about $`-7.5\sqrt t`$ ($`-14.5\sqrt t`$ in most checks for $`G`$ and for the failures). For upper bounds it adds their probability under the fair walk, without the weight $`g`$; for lower bounds it ignores them. The upper bound is correct because $`g_n(t,s)\le1`$ in these states. Condition (2) depends on $`s^2`$ only, and (3) holds as well, since $`s<0`$ and $`s^2\ge t`$ give $`(s-1)^2>t+1`$. So $`g_n(t,s)`$ does not decrease with $`n`$ once the prefix is possible, its limit is 1, and it is 0 for an impossible prefix. Given such a state, the walk without replacement reaches the curve later with probability at most 1, so the lost risk is at most the fair probability of the state.

## 6. Beyond 10^6

Here $`b=F(n,\alpha)\ge F(10^6,1/2)>2`$, so for both parities $`R_n(b)`$ is at most the probability that the fair walk reaches $`b\sqrt t`$ for some $`t\le n`$. Let $`T_0=4194304`$. `freeA.cpp` gives upper bounds $`P_0(b)`$ for this probability, for several $`n`$ from $`10^6`$ to $`T_0`$, with upward rounding, on a grid of $`b`$. The value at the grid point below $`b`$ is an upper bound.

**Lemma 5.** Let $`T\ge T_0`$ be real, $`\eta=e^L>1`$, $`\mu=2b/(1+\sqrt\eta)`$ and $`X=\exp\bigl(-(b^2/2)/\cosh^2(L/4)\bigr)`$. For $`b\le11`$ the probability that the fair walk has not reached $`b\sqrt t`$ up to time $`T`$ and reaches it for some $`t\in(T,\eta T]`$ is at most

```math
\min\Bigl(X,\ X\,\Phi\bigl(b\tanh(L/4)\bigr)+\frac{1.12}{\sqrt T}\Bigr).
```

The first bound is known. It is the bound for one epoch in the proof of Theorem 1 of Howard, Ramdas, McAuliffe and Sekhon ([arXiv:1810.08240](https://arxiv.org/abs/1810.08240)): their constant $`k_1=(\eta^{1/4}+\eta^{-1/4})/\sqrt2`$ has $`k_1^2=2\cosh^2(L/4)`$. Adding such bounds over blocks of geometric length is the standard method called peeling. We include the short proof. The second bound refines the first by using that the curve was not reached before.

*Proof.* $`b\sqrt t`$ is concave, so on $`[T,\eta T]`$ it lies above its chord $`\ell(t)=x+\kappa t`$, where $`\kappa=b/(\sqrt T(1+\sqrt\eta))`$ and $`x=b\sqrt T\sqrt\eta/(1+\sqrt\eta)`$. Since $`\cosh u\le e^{u^2/2}`$, $`\exp(2\kappa S_t-2\kappa^2t)`$ is a supermartingale that starts from 1, and it is at least $`e^{2\kappa x}`$ when $`S_t\ge\ell(t)`$. By Ville's inequality the probability is at most $`e^{-2\kappa x}`$, and $`2\kappa x=2b^2\sqrt\eta/(1+\sqrt\eta)^2=(b^2/2)/\cosh^2(L/4)`$. This is $`X`$.

For the second bound let $`T'=\lfloor T\rfloor`$, so $`T-1<T'\le T`$. No crossing up to $`T`$ gives $`S_{T'}<b\sqrt{T'}\le\ell(T')`$ (outside $`[T,\eta T]`$ the chord line lies above the concave curve). Starting the supermartingale at $`T'`$, the probability is at most

```math
E\bigl[1\{S_{T'}<b\sqrt{T'}\}\,e^{-2\kappa(\ell(T')-S_{T'})}\bigr]=E\,f\bigl(S_{T'}/\sqrt{T'}\bigr),
```

where $`f`$ increases from 0 to a value at most 1 and then drops to 0 at $`b`$, so its total variation is at most 2. For a standard normal $`Z`$, completing the square gives $`E f(Z)=X\,\Phi(b-\mu')`$ with $`\mu'=2\kappa\sqrt{T'}=\mu\sqrt{T'/T}`$. As $`b-\mu=b\tanh(L/4)`$, we get $`\Phi(b-\mu')\le\Phi(b\tanh(L/4))+0.4\,b/T`$. By the Berry-Esseen bound for steps $`\pm1`$ with the constant 0.4748 (Shevtsova 2011), $`E f(S_{T'}/\sqrt{T'})`$ and $`E f(Z)`$ differ by at most $`2\cdot0.4748/\sqrt{T'}`$. The two errors sum to less than $`(0.9497+4.4/\sqrt T)/\sqrt T<1.12/\sqrt T`$ for $`T\ge T_0`$ and $`b\le11`$. ∎

The first bound $`X`$ needs neither $`T\ge T_0`$ nor a limit on $`b`$.

`large.py` runs the staircase with $`P_0(b)`$ plus the sum of Lemma 5 over $`m`$ equal blocks that cover $`[T_0,n]`$, in interval arithmetic, with blocks of $`n`$ of ratio 1.12, down to $`\alpha=1/250`$, until $`b\ge4.5`$. `check_large.py` proves the same range again with its own boxes and the table of the second program.

**Closed end, $`b\ge4.5`$.** Then $`n>T_0`$, because $`\alpha\ge0.004`$ gives $`0.075\ln n\ge4.5-1-0.7\cdot2.6521`$. Take $`m=\lceil b\ln(n/T_0)/4\rceil`$ blocks, so $`L\le4/b`$. Since $`1/\cosh^2u\ge1-u^2`$, $`X\le e^{1/2-b^2/2}`$. So

```math
R_n(b)\le P_0(4.5)+\bigl(b\ln(n/T_0)/4+1\bigr)e^{1/2-b^2/2},\qquad P_0(4.5)\le0.0004 .
```

* If $`\alpha\ge0.01`$: $`\ln n\le(b-1)/0.075`$, and $`(b(b-1)/0.3+1)e^{1/2-b^2/2}`$ decreases for $`b\ge4.5`$, with a value below 0.0036 there. The total is below $`0.0040<\alpha`$.
* If $`0.004\le\alpha<0.01`$: $`z>2.326`$ and $`\ln n\le(b-2.628)/0.075`$. The total is below $`0.0004+0.0020<\alpha`$, again decreasing in $`b`$.

These numbers are checked by `closed45.py`.

**Theorem 1.** For every even $`n\ge2`$ and every $`\alpha\in[0.0044466,1/2]`$, and for every odd $`n\ge5`$ ($`S_n=+1`$) and every $`\alpha\in[0.0045963,1/2]`$, the risk of ClipAudit with the constant $`F(n,\alpha)`$ is at most $`\alpha`$, also for the rule "at least". So $`\beta(n,\alpha)\le0.075\ln n+0.7z_\alpha+1`$. In particular this holds for all $`n\ge4`$ and $`\alpha\in[0.005,0.5]`$, hence for every $`\alpha`$ between the smallest and the largest in Rivest's table, 0.01 to 0.5.

**Exceptions.**

* $`n=3`$ ($`S_3=+1`$): $`\max_tS_t/\sqrt t\ge\sqrt2`$ has probability $`1/3`$, and $`F(3,\alpha)<\sqrt2`$ for $`z_\alpha<(\sqrt2-1-0.075\ln3)/0.7=0.4740`$. So for the rule "greater than" the formula is false exactly for $`\alpha\in(a,1/3)`$, $`a=Q(0.4740)=0.3177\ldots`$, where $`\beta(3,\alpha)=\sqrt2>F`$. For "at least" the point $`\alpha=a`$, where $`F=\sqrt2`$, is an exception too.
* $`n=1`$: $`\beta(1,\alpha)=1\le F`$. But at $`\alpha=1/2`$, $`F=1`$ and the rule "at least" stops surely.

**The lower ends are nearly sharp.** The formula is false at $`n=10772`$, $`\alpha=0.00444621`$ and at $`n=11973`$, $`\alpha=0.00459591`$ (`sharp.py`, both programs). So the lower ends cannot be lowered by more than $`5\cdot10^{-7}`$.

## 7. Outside that range

The paper makes no claim here: every failure below, for $`n\ge4`$, has $`\alpha<0.0046`$, less than half the smallest $`\alpha`$ in its table.

**Theorem 2.** For every $`n\ge30000`$ there is an $`\alpha\in(0,0.0046)`$ with $`\beta(n,\alpha)>F(n,\alpha)`$. Together with section 7a: for every even $`n\ge352`$ and every odd $`n\ge335`$.

*Proof.* Let $`x=\ln n\ge10.3`$, $`k=\lceil x^2\rceil<x^2+1`$, and let $`P=\prod_{i<k}(A-i)/(n-i)`$, $`A\ge n/2`$, be the probability that the first $`k`$ ballots are all $`+`$. On this event $`S_k/\sqrt k=\sqrt k`$. So for $`\alpha<P`$ every $`b<\sqrt k`$ has $`R_n^{>}(b)\ge P>\alpha`$, that is $`\beta(n,\alpha)\ge\sqrt k\ge x`$.

As $`(A-i)/(n-i)\ge\frac12(1-i/(n-i))`$ and $`-\ln(1-y)\le y/(1-y)`$, we have $`\ln(1/P)\le k\ln2+\delta`$ with $`\delta=\sum_{i<k}i/(n-2i)\le k^2/(2(n-2k))`$. As $`k<x^2+1`$, this is at most $`h(x)=\frac{(x^2+1)^2}{2(e^x-2(x^2+1))}`$. At $`n=30000`$ this is less than 0.194, and it decreases for $`x\ge10.3`$, because $`(\ln h)'=\frac{4x}{x^2+1}-\frac{e^x-4x}{e^x-2x^2-2}<\frac4x-1<0`$.

From $`Q(z)\le e^{-z^2/2}/2`$ we get $`z_P\le\sqrt{2\ln(1/(2P))}\le\sqrt{2(k-1)\ln2+2\delta}\le1.17742x+0.85\,\delta/x`$. So

```math
F(n,P)\le1+0.075x+0.7(1.17742x+0.85\,\delta/x)<1.0113+0.8992x<x,
```

since $`0.1008x>1.038`$. $`F`$ is continuous in $`\alpha`$, so $`F(n,\alpha)<x\le\beta(n,\alpha)`$ for $`\alpha`$ slightly below $`P`$. By Theorem 1 this $`\alpha`$ is below 0.0046. ∎

This $`\alpha`$ is about $`2^{-(\ln n)^2}`$. For fixed $`n`$ and $`\alpha\to0`$ the formula is true again, trivially: $`\beta(n,\alpha)`$ is at most the largest possible value $`\sqrt{\lceil n/2\rceil}`$, while $`F\to\infty`$.

**Theorem 3 (fixed $`\alpha`$).** For each $`\alpha\in(0,1/2]`$ the formula fails for only finitely many $`n`$. If $`N(\alpha)`$ is the last failing $`n`$ (of either parity), then $`\ln N(\alpha)/z_\alpha\to4`$ as $`\alpha\to0`$, that is $`N(\alpha)=\exp\bigl((4+o(1))\sqrt{2\ln(1/\alpha)}\bigr)`$.

*Proof. Upper bound.* With blocks that start at $`t=1`$ (Lemma 5, first bound, which needs no $`T_0`$), for $`n\ge3`$ and $`b\ge2`$: $`R_n(b)\le(b\ln(n)/4+1)e^{1/2-b^2/2}`$. Fix $`\varepsilon>0`$ and let $`y=\ln n\ge4(1+\varepsilon)z`$, $`b=F=1+0.075y+0.7z`$. Then $`b\ge1+z+0.3\varepsilon z`$ and also $`b\ge1+0.075y`$. So $`b^2-z^2\ge c(\varepsilon)(z^2+y^2)`$ with $`c(\varepsilon)>0`$: $`b`$ is a linear function of $`(y,z)`$ which exceeds $`z`$ by at least a fixed multiple of $`y+z`$ on the cone $`y\ge4(1+\varepsilon)z`$. As $`Q(z)\ge\varphi(z)z/(1+z^2)`$ for $`z>0`$, where $`\varphi`$ is the normal density, $`R_n(b)/\alpha\le C(1+y+z)^3e^{-c(\varepsilon)(y^2+z^2)/2}`$. This is below 1 for all such $`n`$ once $`z`$ is large. For fixed $`\alpha`$ let $`y\to\infty`$ in the same bound: $`R_n(F)\to0`$, so there are finitely many failures.

*Lower bound.* Let $`y=4(1-\varepsilon)z`$, $`n=e^y`$ rounded to the wanted parity, $`t=\lfloor\sqrt n\rfloor`$, $`b=z-1/z`$. Then $`b=O(\ln n)=o(t^{1/6})`$, and by Cramér's theorem the fair walk has $`P(S_t\ge b\sqrt t)=(1+o(1))Q(b)`$. For $`s=O(\sqrt t\ln n)`$ the weight $`g_n(t,s)`$ is $`1+o(1)`$, because $`t/n`$ and $`s^2/n`$ tend to 0. Since $`Q(b)/Q(z)\to e>1`$, the risk at $`b`$ exceeds $`\alpha`$ for large $`z`$, hence $`\beta(n,\alpha)\ge z-1/z`$, whereas $`F=1+0.3(1-\varepsilon)z+0.7z=z+1-0.3\varepsilon z<z-1/z`$ for large $`z`$. So $`N(\alpha)\ge e^{4(1-\varepsilon)z}(1+o(1))`$. ∎

**$`\alpha=0.002`$ and $`0.001`$, first and last failing $`n`$.**

| $`\alpha`$ | even $`n`$: first, last | odd $`n`$: first, last |
|---|---|---|
| 0.002 | 2352, 77488 | 2119, 80743 |
| 0.001 | 1400, 210576 | 1277, 210575 |

`ranges.py` (first program) shows that there is no failure from 100 to the first one and from the last one to $`10^6`$. Section 7a covers $`4\le n\le333`$ for all $`\alpha`$, and $`n\le3`$ has no failure at these $`\alpha`$ (Theorem 1 and its exceptions; for $`n\le3`$ the largest possible value of $`S_t/\sqrt t`$ is $`\sqrt2<F`$). `fixed_large.py` finds none from $`10^6`$ until $`b=F\ge4.5`$. Closed end: with $`b\ge4.5`$ and $`\ln n=(b-1-0.7z)/0.075`$, $`z=2.8782`$ or $`3.0903`$,

```math
R_n(b)\le0.0004+\bigl(b\ln(n/T_0)/4+1\bigr)e^{1/2-b^2/2},
```

which is at most $`0.0004+0.0005`$ and $`0.0004+0.0003`$ (`closed45.py`). The second program is `check_ranges.py`. Not every $`n`$ between the first and the last fails: at $`\alpha=0.002`$, (7) fails for $`n=2352`$ and $`2354`$ and holds for $`n=2356`$, by exact counts of paths (`gap2356.py`).

## 7a. Small n, all alpha (computed)

`allalpha.py` runs the staircase of section 5 down to risk 0. The formula holds for *every* $`\alpha\in(0,1/2]`$ for even $`n\le350`$ and for odd $`n`$ with $`5\le n\le333`$. The second program is `check_allok.py`.

`failall.py` gives, for blocks $`n_1\le n\le n_2`$ of one parity up to 30000, an $`\alpha`$ at which it is false for every $`n`$ of the block. With $`p/10^6`$ just below a value $`s/\sqrt t`$, $`\alpha<R_{n_1}(p/10^6)`$ and $`F(n_2,\alpha)<p/10^6`$, Theorems A and B give for these $`n`$

```math
R_n^{>}(F(n,\alpha))\ge R_n(p/10^6)\ge R_{n_1}(p/10^6)>\alpha .
```

This covers every even $`n`$ from 354 and every odd $`n`$ from 335 to 30000. The second program is `check_fail.py`; it stops if there is a gap or if the first $`n`$ is another one.

$`n=352`$ (`n352.py`, counting of paths in integers): at $`b_0=51/\sqrt{77}`$ the risk is 1.00183 times the $`\alpha`$ with $`F(352,\alpha)=b_0`$. So for $`\alpha`$ slightly larger than this one $`F<b_0`$ and the formula is false.

So for $`n\ge4`$ it holds for all $`\alpha`$ exactly when $`n`$ is even and at most 350, or $`n`$ is odd and at most 333.

## 8. The limit law (classical, carried over to the tie)

Darling and Erdős (1956): for the fair walk, $`P(\max_{t\le n}S_t/\sqrt t\le u_n(x))\to\exp(-e^{-x}/(2\sqrt\pi))`$, where $`u_n(x)=(2\lambda+\frac12\ln\lambda+x)/\sqrt{2\lambda}`$ and $`\lambda=\ln\ln n`$.

**Corollary 4.** The same holds for the walk that ends in a tie. So for fixed $`\alpha\in(0,1)`$

```math
\beta(n,\alpha)=\sqrt{2\lambda}+\frac{\frac12\ln\lambda-\ln(2\sqrt\pi)-\ln(-\ln(1-\alpha))}{\sqrt{2\lambda}}+o\Bigl(\frac1{\sqrt\lambda}\Bigr).
```

*Proof.* Let $`b=u_n(x)`$. $`R_n(b)`$ is at most the fair risk up to $`n`$ (Theorem A). For the lower bound take $`t\le n'=n/\lambda^2`$ in (1). By the ratio in section 2, for $`N>n`$ the ratio minus 1 is at most $`s^2/((N-t)^2-s^2)`$, so $`0\le-\ln g_n(t,s)\le Cs^2/n\le C'b^2/\lambda^2\to0`$ uniformly for $`s=s_t\le b\sqrt t+2`$. So $`R_n(b)\ge(1-o(1))`$ times the fair risk up to $`n'`$, and $`\ln\ln n'=\lambda+O(\ln\lambda/\ln n)`$ changes $`u_n`$ by $`o(1/\sqrt\lambda)`$. Odd $`n`$: the same, by section 3. ∎

The law is that of Darling and Erdős. Only the short transfer is written out here.

## 9. Another formula, proved for all n from 100 on and all alpha

```math
G(n,\alpha)=0.25+0.7\ln\ln n+0.55\,z_\alpha+0.05\,z_\alpha^2 .
```

**Theorem 5.** For every $`n\ge100`$ (even $`n`$: a tie; odd $`n`$: $`S_n=+1`$) and every $`\alpha\in(0,1/2]`$, $`R_n(G(n,\alpha))\le\alpha`$. So $`\beta(n,\alpha)\le G(n,\alpha)`$, under both readings of the rule. By Theorem C the risk with constant $`G`$ is then at most $`\alpha`$ for any number of invalid ballots and further candidates ($`G>1`$).

*Proof (computer-assisted).* $`G`$ increases in $`n`$ and in $`z\ge0`$, so the staircase of section 5 applies with $`G`$ in place of $`F`$.

(i) $`100\le n\le10^6`$: `stairG.py`, every $`n`$ up to 1000 and then blocks, from $`\alpha=1/2`$ down to risk 0 or $`b\ge11`$. Here the first program gives up mass only below $`-14\sqrt t`$. For the blocks ($`n\ge1000`$) $`b\ge G(1000,1/2)=1.60>\sqrt2`$, as Theorem B needs.

(ii) $`n>10^6`$, $`b<11`$: $`R_n`$ is at most the risk of the fair walk. $`P_0(b)`$ up to $`T_0=4194304`$ is in `freeG_table`, and the rest comes from Lemma 5 or from the next lemma.

**Lemma 6.** For the fair walk let $`q_i\ge P(S_t\ge b\sqrt t\text{ for some }t\in(T_{i-1},T_i])`$, $`i=1,\ldots,m`$. Then

```math
P(\text{crossing by }T_m)\le1-(1-P_0(b))\prod_i(1-q_i).
```

One may take $`q_i=\min\bigl(X,\ X\,\Phi(b\tanh(L/4))+Q(b)+1.12/\sqrt{T_0}\bigr)`$, with $`X`$ and $`L`$ as in Lemma 5.

*Proof.* "No crossing in a given set of times" is a decreasing event in the independent steps, so by Harris' inequality the probability of the intersection is at least the product. For $`q_i`$: the bound $`X`$ does not use what happened before $`T`$. For the other one, with $`T'=\lfloor T\rfloor`$, the probability of a crossing in $`(T,\eta T]`$ is at most $`E\,h(S_{T'}/\sqrt{T'})`$, where $`h=f`$ below $`b`$ ($`f`$ from Lemma 5) and $`h=1`$ from $`b`$ on. This $`h`$ is nondecreasing from 0 to 1, so the Berry-Esseen bound costs at most $`0.4748/\sqrt{T'}`$, and $`E\,h(Z)=X\,\Phi(b-\mu')+Q(b)`$. ∎

`largeG.py` runs over $`\ln n`$ (blocks of ratio 1.01 in $`\ln n`$) until $`G(n,1/2)\ge11`$.

(iii) $`b\ge11`$, $`n\ge100`$: the bound $`X`$ of Lemma 5 in $`m=\lceil b\ln n/4\rceil`$ blocks from $`t=1`$ gives $`R_n(b)\le(by/4+1)e^{1/2-b^2/2}`$, $`y=\ln n`$. So it is enough that

```math
\Delta=\frac{b^2}2-\frac12-\ln\Bigl(\frac{by}4+1\Bigr)+\ln Q(z)>0 .
```

For fixed $`z`$, $`\Delta`$ increases with $`u=\ln\ln n`$: $`d\Delta/du\ge0.7b-1-0.7/b>0`$. So $`\Delta`$ may be checked at the smallest $`u`$ allowed by $`b\ge11`$ and $`n\ge100`$. Either $`b=11`$: `closedG.py` checks $`\Delta>0`$ there for all $`z`$, by interval boxes. Or $`n=100`$ and $`b\ge11`$, $`z\ge z_0`$: there $`d\Delta/dz\ge b'(b-1/b)-(z+1/z)`$, by $`-(\ln Q)'\le z+1/z`$. Here $`b'=0.55+0.1z>1`$ and $`b>z`$ (the quadratic $`0.05z^2-0.45z+1.319`$ has no real root), and `closedG.py` checks that this is positive from $`z_0`$ on. ∎

Second programs: `check_G.py` for every line of (i), `check_freeG.py` and `check_largeG.py` for (ii), `check_closedG.py` for (iii), on a grid only.

**How close is it?** On our grid of 119 cells, $`n`$ from 100 to $`10^6`$ and $`\alpha`$ from 0.5 to 0.01 (`betatab`, `betatab_odd`, `check_beta.py`), $`G`$ exceeds $`\beta`$ by 5.4% on average and 14.2% at most; for $`\alpha\le0.2`$ by 6.9% at most. Formula (7) on the same grid: 5.7%, 16.5% and 12.2%. So $`G`$ is not much closer on average.

The large excess is at $`n=100`$, $`\alpha=1/2`$ and comes from the jumps of $`\beta`$: $`\beta(100,1/2)=2/\sqrt3=1.1547\ldots`$, but $`\beta(100,\alpha)=\sqrt2`$ for $`\alpha`$ just below 0.4088. At very small $`\alpha`$ $`G`$ is wasteful: 32% high at $`n=100`$, $`\alpha=10^{-10}`$, and for fixed $`n`$ the excess has no bound as $`\alpha\to0`$.
