# When does a bucket brigade balance itself? Proofs

*AI-generated. Three AI referees read these proofs in separate sessions: one Sections 1 to 5, one Section 6, the third everything added after their reports (Theorem 13, the line (8, 1, 38, 38, 40) in Theorem 12, and the sentences on what follows from [BBE99]). All found the text sound with fixes, and the fixes are in. Theorem 14 was found by the third referee and has been checked by hand by two other AI sessions only. No human has checked any of this, and there is no Lean proof. Section 7 says what was checked by program.*

Back to the [README](README.md).

**Sources and credit.**

* **[BE96]** Bartholdi and Eisenstein, [Oper. Res. 44 (1996), 21–34](https://doi.org/10.1287/opre.44.1.21): the model, the linear system when nobody is blocked, balance for speeds in increasing order; simulations (with work stations) showing long-run behaviour that depends on the start.
* **[BBE99]** Bartholdi, Bunimovich and Eisenstein, [Oper. Res. 47(3) (1999), 488–491](https://doi.org/10.1287/opre.47.3.488): the picture for two and three workers. It states the result of Section 2 on the basis of eigenvalues and a computer search for cycles. It uses the characteristic polynomial at the balanced point to show that $`v_1\lt v_n`$ is necessary (its Lemma 1). It gives the three-worker form of the cycle of Section 4, where the balanced point is unstable. It also remarks (p. 489), without printing an example, that for more than three workers a fastest last worker is not enough.
* **[ADLM26]** Alghouass, Driouch, Lagmah and Meunier, [arXiv:2604.17127](https://arxiv.org/abs/2604.17127) (2026): uniqueness of the balanced point, experiments, the remark that the 1999 paper gives no proof outside $`v_1\lt v_2\lt v_3`$, and four or more workers named as an open problem.
* What was not read is listed in [PRIOR_WORK.md](PRIOR_WORK.md).

**What is offered here.** A proof of the three-worker statement, for which we know of no published proof (Section 2). For every $`n\ge4`$, explicit lines in which a stable balance and a slower cycle coexist, with proof (Section 4). Three explicit conditions on the speeds that guarantee balance from every start for any $`n`$ (Section 5). For four workers, in one part of the speed space, the exact condition for a balanced point that is stable and reached from every start, and further traps (Section 6). Section 3 is a lemma that follows from [BE96].

## 1. The model

A line is the interval $`[0,1]`$. Workers $`1,\dots,n`$ carry one item each, with speeds $`v_1,\dots,v_n>0`$. A start is $`0=x_1\le x_2\le\dots\le x_n\le1`$.

* Worker $`i`$ moves forward at speed $`v_i`$. Passing is not allowed. A worker who catches up with the next one is *blocked* and moves with that worker's speed until the item is finished.
* When worker $`n`$ reaches 1 the item is finished. At that instant worker $`n`$ takes the item of worker $`n-1`$, worker $`n-1`$ takes the item of worker $`n-2`$, and so on; worker 1 starts a new item at 0. This *reset* takes no time.
* Equal positions are allowed (several workers at one place, also at 0 or at 1). If $`x_n=1`$ the item is finished at once, in time 0. A worker at 1 waits there.

Worker $`n`$ is never blocked, so an item takes the time $`(1-x_n)/v_n`$. Put $`r_i=v_i/v_n`$, so $`r_n=1`$; $`T=1-x_n`$ (time in units of $`1/v_n`$); $`V=v_1+\dots+v_n`$; $`S=r_1+\dots+r_{n-1}`$, so $`V/v_n=1+S`$. The stopping points are

```math
y_n=1,\qquad y_i=\min(x_i+r_iT,\;y_{i+1})\quad(i=n-1,\dots,1),\qquad\text{(1)}
```

and the next start is $`F(x)=(0,y_1,\dots,y_{n-1})`$.

*Why (1) holds.* The path of worker $`n`$ is a straight line. Suppose the path $`f`$ of worker $`i+1`$ is concave in time. The free path of worker $`i`$ is a straight line $`g`$ with $`g(0)\le f(0)`$. The function $`g-f`$ is convex and starts at most 0, so once $`g`$ is above $`f`$ it stays above. So worker $`i`$ follows $`g`$ until catching up, and from then on is held behind worker $`i+1`$ until the reset. The path of worker $`i`$ is $`\min(g,f)`$, again concave, and it ends at $`\min(x_i+r_iT,y_{i+1})`$.

The map $`F`$ is continuous and piecewise linear.

*Balanced* means $`x=F(x)`$: every worker covers the same stretch for every item. Adding up $`x_{i+1}=x_i+r_iT`$ gives the one unblocked balanced point

```math
x^*_i=\frac{v_1+\dots+v_{i-1}}{V},\qquad T^*=\frac{v_n}{V}=\frac1{1+S}.
```

It is the only balanced point [ADLM26]. A short proof: let $`y_i=x_{i+1}`$ for all $`i\lt n`$. If worker $`i`$ is blocked then $`y_{i+1}=y_i=x_{i+1}`$, so worker $`i+1`$ has not moved. A worker who has not moved, although $`T>0`$, is held by a next worker at the same place who has not moved either; going on, worker $`n`$ has not moved, so $`T=0`$ after all. Then $`x_n=1`$ and nobody moves, $`x_{i+1}=y_i=x_i`$ for all $`i\lt n`$, so $`x_n=x_1=0`$, a contradiction. So nobody is blocked and $`x_{i+1}=x_i+r_iT`$, which gives $`x^*`$.

At $`x^*`$ all inequalities are strict, $`x^*_i+r_iT^*=x^*_{i+1}\lt x^*_{i+2}`$ (with $`x^*_{n+1}=1`$), so nobody is blocked for starts near $`x^*`$.

"The line balances from every start" means $`F^k(x)\to x^*`$ for every start $`x`$. Starts are numbered $`k=0,1,2,\dots`$, and $`T_k`$ is the value of $`T`$ for start $`k`$.

**Output.** Let $`s_i=x_i+r_iT-y_i\ge0`$ be the work lost by worker $`i`$ through blocking ($`s_n=0`$). The average of $`\sum_i(y_i-x_i)`$ over many items is 1, because start $`k+1`$ is the shifted set of stopping points. So the average of $`T(1+S)`$ equals 1 plus the average of $`\sum s_i`$, and

```math
\text{output}=\frac{V}{1+\text{average lost work per item}}\le V.\qquad\text{(2)}
```

Also $`T\le1`$, so the output is at least $`v_n`$.

## 2. Three workers

**Theorem 1.** Three workers balance from every start if and only if $`v_1\lt v_3`$ and $`v_2\lt v_1+v_3`$.

(The statement is in [BBE99]. The part $`v_1\lt v_2\lt v_3`$ is proved in [BE96].)

Scale $`v_3=1`$ and write $`a=v_1`$, $`b=v_2`$, $`T^*=1/(1+a+b)`$, $`e_k=T_k-T^*`$.

**Recurrence.** $`x_3(k)=1-T_k`$. For $`k\ge1`$, $`x_2(k)=y_1(k-1)=\min(aT_{k-1},x_3(k))=\min(aT_{k-1},1-T_k)`$. Since $`T_{k+1}=1-y_2(k)=1-\min(1,x_2(k)+bT_k)`$,

```math
T_{k+1}=\max\bigl(0,\;1-bT_k-aT_{k-1},\;(1-b)T_k\bigr),\qquad k\ge1.\qquad\text{(3)}
```

Put $`s_k=T_{k+1}+bT_k+aT_{k-1}-1=e_{k+1}+be_k+ae_{k-1}`$. By (3), $`s_k\ge0`$.

**Case A: $`a\lt1`$, $`a\le b\lt1+a`$.** If $`s_k>0`$ then $`T_{k+1}=\max(0,(1-b)T_k)\le(1-a)T_k+aT_{k-1}`$. So in all cases

```math
s_k\,\bigl(e_{k+1}-(1-a)e_k-ae_{k-1}\bigr)\le0.
```

Let $`d=1+a-b>0`$ and

```math
V_k=(e_k+ae_{k-1})^2-\tfrac d2\,(e_k^2+ae_{k-1}^2)+\tfrac d2\,(e_k-e_{k-1})^2 .
```

Expanding (an identity in $`e_{k-1},e_k,e_{k+1},a,b`$),

```math
V_{k+1}-V_k=-\tfrac d2(1-a)(e_k-e_{k-1})^2+s_k\,\bigl(e_{k+1}-(1-a)e_k-ae_{k-1}\bigr)\le-\tfrac d2(1-a)(e_k-e_{k-1})^2 .
```

$`V_k`$ is bounded because $`0\le T\le1`$. Hence $`\sum_k(T_k-T_{k-1})^2\lt\infty`$.

**Case B: $`b\lt a\lt1`$.** Now $`b\lt1`$, so $`(1-b)T_k\ge0`$, and (3) says that $`s_k\ge0`$, $`u_k:=T_{k+1}-(1-b)T_k\ge0`$ and $`s_ku_k=0`$. Hence $`0\le s_ku_{k+1}=s_k(u_{k+1}-u_k)`$, that is

```math
0\le(e_{k+1}+be_k+ae_{k-1})\,\bigl(e_{k+2}-(2-b)e_{k+1}+(1-b)e_k\bigr).
```

With

```math
\begin{aligned}
P(x,y,z)={}&-\tfrac a2x^2+\bigl(\tfrac{b^2}2-1\bigr)y^2+\tfrac a2z^2+\tfrac{ab-b}2\,xy\\
&+\bigl(\tfrac{ab}2-a+\tfrac b2+1\bigr)yz+\bigl(-\tfrac{ab}2+a+\tfrac b2\bigr)xz
\end{aligned}
```

the right side equals $`P(e_k,e_{k+1},e_{k+2})-P(e_{k-1},e_k,e_{k+1})-Q/2`$, where, with $`D_+=e_{k+2}-e_{k+1}`$, $`D=e_{k+1}-e_k`$, $`D_-=e_k-e_{k-1}`$,

```math
\begin{aligned}
Q&=a(D_++D_-)^2+b(1+a)(D_++D_-)D+\bigl(b^2+(1-a)(2-b)\bigr)D^2\\
&=a\Bigl(D_++D_-+\frac{b(1+a)D}{2a}\Bigr)^2+c\,D^2,\qquad c=(1-a)\Bigl[2-b-\frac{b^2(1-a)}{4a}\Bigr].
\end{aligned}
```

Since $`b\lt a\lt1`$, $`b^2(1-a)/(4a)\lt\frac14`$ and $`c>0`$. So $`P`$ increases by at least $`\frac c2(T_{k+1}-T_k)^2`$ at each step. $`P`$ is bounded, so again $`\sum(T_{k+1}-T_k)^2\lt\infty`$.

**End of the proof of "if".** In both cases $`T_{k+1}-T_k\to0`$. By (3) every limit point $`t`$ of $`T_k`$ satisfies $`t=\max(0,1-(a+b)t,(1-b)t)`$. $`t=0`$ would give $`0\ge1`$. For $`t>0`$ we have $`t>(1-b)t`$, so $`t=1-(a+b)t`$, that is $`t=T^*`$. So $`T_k\to T^*`$, $`x_3\to1-T^*=x^*_3`$, and $`x_2=\min(aT_{k-1},1-T_k)\to\min(aT^*,(a+b)T^*)=x^*_2`$. (The roots of $`z^2+bz+a`$ lie inside the unit circle exactly if $`a\lt1`$ and $`b\lt1+a`$. So the line passes the root test, and by Section 3 the approach is exponential.)

**"Only if".** Outside the region one of the following holds.

1. $`a\lt1`$, $`b\ge1+a`$. With $`h=a/(1+a)`$: $`(0,0,h)\to(0,h,1)\to(0,0,h)`$. First step: $`T=1/(1+a)`$, $`aT=h`$, $`bT\ge1`$. Second step: $`T=0`$. A 2-cycle.
2. $`a\ge1`$, $`b\ge1`$. $`(0,0,0)\to(0,1,1)\to(0,0,1)\to(0,0,0)`$. A 3-cycle.
3. $`a=1`$, $`b\lt1`$. Near $`x^*`$ the map is linear in $`(x_2,x_3)`$ with characteristic polynomial $`z^2+bz+1`$ (Section 3), whose two different roots lie on the unit circle. Starts near $`x^*`$, other than $`x^*`$, stay on ellipses around $`x^*`$ and do not converge.
4. $`a>1>b`$. The polynomial $`z^2+bz+a`$ has $`b^2\lt4a`$, so two complex roots of size $`\sqrt a>1`$. In a suitable norm the map expands distances to $`x^*`$ near $`x^*`$, so an orbit can converge to $`x^*`$ only by landing on it. But only $`x^*`$ is mapped to $`x^*`$: if $`F(x)=x^*`$ then the stopping points $`x^*_2\lt x^*_3\lt1`$ are all different, so nobody was blocked, $`aT=x^*_2`$ gives $`T=T^*`$, and then $`x_3=x^*_3`$ and $`x_2=x^*_3-bT^*=x^*_2`$. So in this case *no* start except $`x^*`$ itself leads to balance. ∎

## 3. The local test (a lemma, from the linear system of [BE96])

**Lemma 2.** Let $`p(z)=v_nz^{n-1}+v_{n-1}z^{n-2}+\dots+v_2z+v_1`$. The balanced point is asymptotically stable (starts near it stay near it and converge to it) if and only if all roots of $`p`$ satisfy $`|z|\lt1`$. Then the approach is exponential. If all roots satisfy $`|z|\le1`$ and one has $`|z|=1`$, there are starts arbitrarily near $`x^*`$ that do not converge to it.

*Proof.* Near $`x^*`$, with $`d=x-x^*`$ ($`d_1=0`$), $`T`$ changes by $`-d_n`$ and the map is $`d'_{i+1}=d_i-r_id_n`$ for $`i=1,\dots,n-1`$. If $`z`$ is an eigenvalue with eigenvector $`d`$, multiply the $`i`$-th equation by $`z^{i-1}`$ and add:

```math
z^id_{i+1}=-(r_1+r_2z+\dots+r_iz^{i-1})\,d_n .
```

For $`i=n-1`$ this is $`p(z)d_n/v_n=0`$. If $`d_n=0`$ then $`zd_{i+1}=d_i`$ for $`i=1,\dots,n-1`$. For $`z=0`$ this gives $`d_i=0`$ for all $`i\le n-1`$; for $`z\ne0`$ it gives $`d_2=0`$, $`d_3=0`$, … in turn. So $`d=0`$ in both cases. Hence for an eigenvector $`d_n\ne0`$, every eigenvalue is a root of $`p`$, each root is an eigenvalue with one eigenvector up to scale, and by the same elimination on $`\det(z-A)`$ (or by continuity from the case of distinct roots) $`p/v_n`$ is the characteristic polynomial.

If all roots are inside the unit circle, nearby starts converge exponentially. If some root $`z`$ has $`|z|\ge1`$, start at $`x^*`$ plus a small multiple of the real part of its eigenvector. For $`|z|=1`$ the orbit stays near $`x^*`$, follows the linear map for ever and does not converge. For $`|z|>1`$ it leaves a fixed neighbourhood of $`x^*`$, however small the multiple. ∎

(For a root outside the circle this says "not stable". It does not exclude that every orbit, after leaving, comes back to $`x^*`$ in the end. For $`n\ge4`$ we have no proof that excludes it.)

[BE96] prints the matrix in terms of the gaps $`x_{i+1}-x_i`$. Its characteristic polynomial is $`(z-1)p(z)/v_n`$, the factor $`z-1`$ being the fixed total length. For $`n=3`$ the lemma gives exactly the region of Theorem 1.

**Corollary 3.** If all roots of $`p`$ are inside the unit circle then

* (a) $`v_1\lt v_n`$ (already in [BBE99]);
* (b) $`v_n-v_{n-1}+v_{n-2}-\dots>0`$;
* (c) $`v_i\lt\binom{n-1}{i-1}v_n`$ for $`i=1,\dots,n-1`$, hence $`V\lt2^{n-1}v_n`$ ($`n\ge2`$);
* (d) for $`n\ge3`$, $`V\lt2^{n-2}(v_1+v_n)`$.

Conversely $`v_1+\dots+v_{n-1}\lt v_n`$ is enough for the root condition.

*Proof.* Let $`z_1,\dots,z_{n-1}`$ be the roots, $`t_j=|z_j|\lt1`$, $`v_n=1`$. (a) $`v_1`$ is the product of the $`t_j`$. (b) $`(-1)^{n-1}p(-1)=\prod(1+z_j)>0`$. (c) The coefficients are elementary symmetric functions of the roots. (d) $`V=p(1)=\prod|1-z_j|\le\prod(1+t_j)`$. For $`s,t\in[0,1)`$, $`(1+s)(1+t)\le2(1+st)`$ because $`(1-s)(1-t)\ge0`$, and strictly here. Applying this $`n-2`$ times, the product is less than $`2^{n-2}(1+t_1\cdots t_{n-1})=2^{n-2}(1+v_1)`$. Converse: for $`|z|\ge1`$, $`|v_1+\dots+v_{n-1}z^{n-2}|\le(v_1+\dots+v_{n-1})|z|^{n-2}\lt v_n|z|^{n-1}`$. ∎

## 4. A stable balance and a slower cycle in the same line, for every n from 4 on

**Theorem 4.** Let $`n\ge3`$ and $`v_i>v_1+v_n`$ for every $`i=2,\dots,n-1`$. Put $`h=v_1/(v_1+v_n)`$. Then

```math
(0,\dots,0,h)\to(0,h,1,\dots,1)\to(0,0,h,1,\dots,1)\to\dots\to(0,\dots,0,h)
```

is a cycle of period $`n-1`$, with output $`(n-1)(v_1+v_n)\lt V`$. If also $`v_1\lt v_n`$ it attracts an open set of starts: let $`m=\min(v_2,\dots,v_{n-1})`$ and $`g=1-v_n/m-h>0`$. Every start with $`|x_n-h|\le g`$, wherever the others are, is after $`n-1`$ items at a point $`(0,\dots,0,t)`$ with $`t-h=-(v_1/v_n)(x_n-h)`$, and so converges to the cycle.

*Proof.* Take $`v_n=1`$, so $`h=r_1/(1+r_1)`$, $`1-h=1/(1+r_1)`$, and $`g>0`$ because $`m>1+r_1`$. Take a start with $`x_n=q`$, $`|q-h|\le g`$, $`0\le q`$. Then $`T=1-q\ge1-h-g=1/m`$, so $`r_iT\ge1`$ and $`y_i=1`$ for $`i=2,\dots,n-1`$ (from $`i=n-1`$ downwards), and $`y_1=\min(r_1(1-q),1)`$. We have $`r_1(1-q)=h-r_1(q-h)`$. If $`r_1\lt1`$ this is less than 1, so $`y_1=t`$ with $`t-h=-r_1(q-h)`$. If $`q=h`$, $`y_1=h`$ for any $`r_1`$. The next start is $`(0,t,1,\dots,1)`$. While $`x_n=1`$ we have $`T=0`$ and nobody moves, so each reset only shifts: $`(0,0,t,1,\dots,1)`$, …, $`(0,\dots,0,t)`$ after $`n-2`$ such resets. In total $`n-1`$ items. $`|t-h|\le|q-h|`$, so the argument repeats, and $`|t-h|`$ shrinks by the factor $`v_1/v_n`$ each period. For $`q=h`$ the period takes the time $`(1-h)/v_n=1/(v_1+v_n)`$, giving $`n-1`$ items. The $`n-1`$ starts are different, so the period is $`n-1`$. Finally $`(n-1)(v_1+v_n)=(v_1+v_n)+(n-2)(v_1+v_n)\lt V`$. ∎

For $`n=3`$ this is the 2-cycle known from [BBE99], and there it occurs only when the balanced point is not stable.

**Items finished in time 0.** In this cycle all $`n-1`$ items of a period are finished at one instant: the first after the time $`1/(v_1+v_n)`$, the other $`n-2`$ in time 0, because workers $`2,\dots,n`$ are then all at the end. The rules of Section 1 give this, and [BBE99] itself counts such items: the cycles it lists for its Regions 2 and 3 contain them. The cycles of Theorem 13 contain them too. So the slower cycles given in this file for $`n\ge6`$ all contain items finished in time 0. For $`n=4`$ and $`n=5`$ the four examples of Theorem 12 have none.

**Theorem 5.** For every $`n\ge4`$ there is an open set of speeds for which the balanced point attracts all nearby starts and the cycle of Theorem 4 also attracts an open set of starts. Explicitly: $`v_i=\binom{n-1}{i-1}t^{n-i}`$ with $`t=1-1/(4n)`$. The value $`t=9/10`$ works for $`n=4,\dots,8`$. For $`n=4`$ it gives $`v=(729,2430,2700,1000)`$, with output 5187 on the cycle against 6859 at balance (ratio $`273/361=0.756`$).

*Proof.* Here $`p(z)=(z+t)^{n-1}`$, all roots are $`-t`$. For $`2\le i\le n-1`$,

```math
v_i\ge(n-1)t^{n-2}\ge(n-1)\Bigl(1-\frac{n-2}{4n}\Bigr)\ge\tfrac34(n-1)\ge\tfrac94>2>v_1+v_n,
```

since $`v_1=t^{n-1}\lt1=v_n`$. Both the root condition and the inequalities $`v_i>v_1+v_n`$, $`v_1\lt v_n`$ are open conditions. For $`t=9/10`$, $`n=4`$: $`2430>1729`$; the cases $`n=5,\dots,8`$ are read off the table in the [README](README.md#trapped-lines). ∎

So for $`n\ge4`$ the root test does not decide balance from every start.

**Theorem 6 (how slow).** Let $`n\ge4`$. Among lines that pass the root test and satisfy $`v_i>v_1+v_n`$ ($`2\le i\le n-1`$), the ratio of the output on the cycle of Theorem 4 to the output at balance, $`(n-1)(v_1+v_n)/V`$, is always strictly greater than $`(n-1)/2^{n-2}`$, and $`(n-1)/2^{n-2}`$ is its infimum. It is not attained. ($`n=4`$: 3/4; $`n=5`$: 1/2; $`n=6`$: 5/16.)

*Proof.* Corollary 3(d) gives the strict bound. For $`v_i=\binom{n-1}{i-1}t^{n-i}`$ with $`t\to1`$ the ratio is $`(n-1)(1+t^{n-1})/(1+t)^{n-1}\to(n-1)/2^{n-2}`$. ∎

What this does not say: it concerns this family of cycles only. For an arbitrary orbit of a line that passes the root test we only have, from (2) and Corollary 3(c), output$`/V\ge v_n/V>2^{-(n-1)}`$. Whether $`(n-1)/2^{n-2}`$ bounds the long-run output of every orbit is open ([CONJECTURES.md](CONJECTURES.md)).

**Theorem 13 (a second family; numbered late because it was added late).** Let $`n\ge3`$, $`1\le j\le n/2`$, $`W=v_j+v_n`$, and suppose

* (i) $`v_1\le v_2\le\dots\le v_j`$;
* (ii) $`v_i\ge W`$ for $`j+1\le i\le n-j`$;
* (iii) $`v_{n-j+m}+v_m\ge W`$ for $`1\le m\le j-1`$.

(a) The start with $`x_i=0`$ for $`i\le n-j`$ and $`x_{n-j+m}=v_m/W`$ for $`1\le m\le j`$ lies on a cycle of period $`n-j\ge2`$, with output $`(n-j)W\le V`$. The output equals $`V`$ only if all inequalities in (ii) and (iii) are equalities. So no such line balances from every start. In each period $`n-j-1`$ items are finished in time 0.

(b) If the inequalities in (ii) and (iii) are strict and $`v_j\lt v_n`$, the cycle attracts all starts near it.

(c) For $`j=2`$ and every $`n\ge5`$ there are lines that satisfy the strict inequalities, pass the root test and have $`v_2\lt v_1+v_n`$, so that Theorem 4 does not apply to them. An example for $`n=5`$ is (1, 7, 20, 25, 12): period 3, start $`(0,0,0,1/19,7/19)`$, output 57 against $`V=65`$.

*Proof.* Take $`v_n=1`$ and write $`A(T)`$ for the start with $`n-j`$ zeros followed by $`r_1T,\dots,r_jT`$. Put $`T^*=1/(1+r_j)`$ (in this proof only). The start in (a) is $`A(T^*)`$.

(a) From $`A(T^*)`$ the first item takes the time $`1-r_jT^*=T^*`$. Go down from $`y_n=1`$. For $`m=j-1,\dots,1`$ the free endpoint of worker $`n-j+m`$ is $`r_mT^*+r_{n-j+m}T^*\ge(1+r_j)T^*=1`$ by (iii), so $`y_{n-j+m}=1`$. For $`i=n-j,\dots,j+1`$ the free endpoint is $`r_iT^*\ge1`$ by (ii), so $`y_i=1`$. For $`i\le j`$ we have $`x_i=0`$, since $`j\le n-j`$. The free endpoints $`r_iT^*`$ are at most $`r_jT^*\lt1`$ and do not decrease with $`i`$ by (i), so $`y_i=r_iT^*`$. The next start is $`(0,r_1T^*,\dots,r_jT^*,1,\dots,1)`$ with $`n-j-1`$ ones. While $`x_n=1`$ an item takes time 0, nobody moves and the reset shifts everything by one place. After $`n-j-1`$ such items the start is $`A(T^*)`$ again. The $`n-j`$ starts contain $`n-j-1,\dots,1,0`$ ones, so they are different. The period takes the time $`T^*/v_n=1/W`$. Finally

```math
V-(n-j)W=\sum_{i=j+1}^{n-j}(v_i-W)+\sum_{m=1}^{j-1}(v_{n-j+m}+v_m-W)\ge0,
```

because the right side contains every speed once except $`v_j`$ and $`v_n`$, whose sum is $`W`$, and it has $`n-j-1`$ terms. The start is not balanced, since $`n-j\ge2`$ gives $`x_2=0`$. So the line does not balance from every start.

(b) $`F`$ is continuous, so a start near any other point of the cycle is near $`A(T^*)`$ after fewer than $`n-j`$ items. So take a start near $`A(T^*)`$. The first item takes a time $`T`$ near $`T^*`$, and by strictness again $`y_i=1`$ for $`i>j`$, while $`y_i`$ is near $`r_iT^*`$ for $`i\le j`$. After $`n-j-1`$ items of time 0 the start is $`(0,\dots,0,y_1,\dots,y_j)`$ with $`n-j`$ exact zeros. Now let $`T'=1-y_j`$. In the next period workers $`1,\dots,j`$ start at 0, because $`j\le n-j`$, so their endpoints are exactly $`r_iT'`$, and after it the start is $`A(T')`$. From $`A(T)`$ with $`T`$ near $`T^*`$ the same computation leads to $`A(1-r_jT)`$ after one period, and $`1-r_jT-T^*=-r_j(T-T^*)`$. Since $`r_j\lt1`$ this stays near $`T^*`$ and converges to it.

(c) Take $`p(z)=(z+t)^{n-3}(z+d)^2`$ with $`t=1-d^2`$ and $`d>0`$ small. All roots are inside the unit circle and $`v_n=1`$. We have $`v_1=d^2t^{n-3}`$ and $`v_2=2dt^{n-3}+O(d^2)`$, so $`v_1\lt v_2\lt v_1+v_n`$ for small $`d`$. Next $`v_3=t^{n-3}+2(n-3)dt^{n-4}+O(d^2)=1+2(n-3)d+O(d^2)`$, so $`v_3-W=2(n-4)d+O(d^2)>0`$. For $`4\le i\le n-1`$, $`v_i`$ tends to $`\binom{n-3}{i-3}\ge2`$ and $`W`$ tends to 1 as $`d\to0`$; this gives (ii) for the other $`i`$ and (iii). For (1, 7, 20, 25, 12): $`W=19`$, $`v_3=20>19`$, $`v_4+v_1=26>19`$, $`7\lt13`$; the root test is run exactly in [check_second.py](checks/check_second.py). ∎

For $`j=1`$ this is the cycle of Theorem 4. For $`n=4`$, $`j=2`$, condition (iii) reads $`v_1+v_3\ge v_2+v_4`$, which contradicts Corollary 3(b), so such a line never passes the root test. The family, a short proof of (a), the argument for (b) and the example (1, 7, 20, 25, 12) come from the report of referee B. Part (c) for every $`n\ge5`$ and the write-up were added by the AI author. In the lines of (c) the ratio tends to $`(n-2)/2^{n-3}`$ as $`d\to0`$, which for $`n\ge5`$ is larger than the value $`(n-1)/2^{n-2}`$ of Theorem 6.

## 5. Any number of workers: three conditions that guarantee balance from every start

### 5a. A last worker faster than all the others together

**Theorem 7.** If $`v_1+\dots+v_{n-1}\lt v_n`$, the line balances itself from every start, whatever the order of the first $`n-1`$ workers. The approach is exponential.

The constant 1 cannot be improved: for no $`c>1`$ does $`v_1+\dots+v_{n-1}\lt cv_n`$ suffice. For a stable balance this follows at once from Lemma 1 of [BBE99] ($`v_1\lt v_n`$ is necessary): take $`v=(1+e,e,\dots,e,1)`$ with small $`e>0`$. For "from every start", as the words are used here, see the lines at the end of the proof. It is not claimed as a result of ours.

*Proof.* $`S\lt1`$. By (1), $`x_{i+1}(k+1)=y_i(k)`$ is the minimum of 1 and of the numbers $`x_j(k)+r_jT_k`$, $`i\le j\le n-1`$. Unroll this backwards in time from $`x_i(k)`$. We get $`x_i(k)`$ as the minimum of the values of *paths*. A path starts at worker $`i`$, time $`k`$. Each step back in time goes from worker $`i'+1`$ to some worker $`j`$ with $`i'\le j\le n-1`$, and collects $`r_jT`$ at that time. A path stops with value (collected sum) if it reaches worker 1 ($`x_1=0`$), with (collected sum) + 1 if it takes the option "1", and with (collected sum) $`+\,x_j(0)`$ if it reaches time 0.

*Upper bound.* The path $`n,n-1,\dots,1`$ gives, for $`k\ge n-1`$, $`x_n(k)\le r_{n-1}T_{k-1}+\dots+r_1T_{k-n+1}`$, so

```math
T_k\ge1-S\max(T_{k-1},\dots,T_{k-n+1}).\qquad\text{(4)}
```

Hence among any $`n`$ consecutive $`T`$'s one is at least $`c:=1/(1+S)`$: if the first $`n-1`$ are smaller than $`c`$, the last is greater than $`1-Sc=c`$.

*Paths are short.* Let $`r=\min r_j`$. A path that goes back $`\ell`$ steps collects at least $`rc\lfloor\ell/n\rfloor`$. Choose $`L`$ with $`rc\lfloor L/n\rfloor>1`$. As $`x_i(k)\le1`$, a path that attains the minimum goes back at most $`L`$ steps. So for $`k>L`$ it never reaches time 0: it ends at worker 1, or takes the option "1".

*Lower bound.* A step back lowers the worker number by at most one. So a path from $`n`$ that ends at worker 1 arrives at each of $`n-1,n-2,\dots,1`$ at least once, and arriving at $`j`$ collects $`r_j`$ times a $`T`$. So for $`k>L`$ either $`x_n(k)=1`$, that is $`T_k=0`$, or $`x_n(k)\ge S\min(T_{k-1},\dots,T_{k-L})`$. In both cases ($`S\lt1`$ and $`T\le1`$)

```math
T_k\le1-S\min(T_{k-1},\dots,T_{k-L}).\qquad\text{(5)}
```

Let $`M`$ and $`m`$ be the upper and lower limits of $`T_k`$. (4) gives $`m\ge1-SM`$ and (5) gives $`M\le1-Sm`$. Subtract: $`M-m\le S(M-m)`$, so $`M=m=1/(1+S)=T^*`$. The same two bounds for $`x_i(k)`$, with $`r_{i-1},\dots,r_1`$ in place of $`r_{n-1},\dots,r_1`$, give $`x_i(k)\to(r_1+\dots+r_{i-1})T^*=x^*_i`$ (the option "1" is excluded for large $`k`$, since $`x_i=1`$ would force $`T=0`$). Since $`x^*`$ attracts, Lemma 2 and Corollary 3 give the exponential rate.

*The constant, checked directly from Section 3 and without [BBE99].* Take $`n\ge3`$ and $`v=(1,e,\dots,e,1)`$ with small $`e>0`$, so the first $`n-1`$ speeds add up to $`1+(n-2)e`$, as close to $`v_n=1`$ as we like. Then $`p(z)=z^{n-1}+e(z^{n-2}+\dots+z)+1`$ reads the same backwards, so with $`z`$ also $`1/\bar z`$ is a root. For $`e=0`$ the roots are simple and lie on the unit circle. For small $`e`$ they are still simple and near the old ones, and a root off the circle would bring a second one near the same old root. So all roots lie on the unit circle, and by Lemma 2 there are starts that do not converge. (For $`n=2`$, $`v=(1,1)`$ alternates.) ∎

### 5b. Speeds that are nearly in increasing order

**Lemma 8 (energy).** For a start $`x`$ put $`q_i=x_{i+1}-x_i`$ ($`i=1,\dots,n-1`$), $`q_n=1-x_n=T`$, $`z_i=q_i-r_iT`$ (so $`z_n=0`$), $`s_i`$ as in Section 1 ($`s_0=s_n=0`$), $`g_i=s_i-s_{i+1}`$ ($`i=0,\dots,n-1`$), and $`E=\sum_{i=1}^nq_i^2/r_i`$. With primes for the next start,

```math
E'=E-\sum_{i=1}^{n-1}\Bigl(\frac1{r_i}-\frac1{r_{i+1}}\Bigr)z_i^2-\sum_{i=0}^{n-1}\frac{g_i^2}{r_{i+1}}-2\sum_{i=1}^{n-1}\frac{s_iq'_i}{r_i}.\qquad\text{(6)}
```

*Proof.* $`y_i=x_i+r_iT-s_i`$ gives $`q'_{i+1}=y_{i+1}-y_i=q_i+(r_{i+1}-r_i)T+g_i=z_i+r_{i+1}T+g_i`$ for $`i=0,\dots,n-1`$, with $`q_0=r_0=z_0=0`$. Then

```math
\begin{aligned}
E'&=\sum_{i=0}^{n-1}\frac{(z_i+r_{i+1}T+g_i)^2}{r_{i+1}}\\
&=\sum\frac{z_i^2}{r_{i+1}}+T^2\sum r_{i+1}+2T\sum z_i+2T\sum g_i+2\sum\frac{z_ig_i}{r_{i+1}}+\sum\frac{g_i^2}{r_{i+1}},\\
E&=\sum_{i=1}^n\frac{(z_i+r_iT)^2}{r_i}=\sum\frac{z_i^2}{r_i}+2T\sum z_i+T^2\sum r_i .
\end{aligned}
```

$`\sum g_i=s_0-s_n=0`$. So $`E'-E=-\sum(1/r_i-1/r_{i+1})z_i^2+2\sum z_ig_i/r_{i+1}+\sum g_i^2/r_{i+1}`$. Finally $`z_i=q'_{i+1}-r_{i+1}T-g_i`$, so

```math
2\sum\frac{z_ig_i}{r_{i+1}}=2\sum\frac{q'_{i+1}g_i}{r_{i+1}}-0-2\sum\frac{g_i^2}{r_{i+1}},\qquad
\sum_{i=0}^{n-1}\frac{q'_{i+1}(s_i-s_{i+1})}{r_{i+1}}=\sum_{i=1}^{n-1}s_i\Bigl(\frac{q'_{i+1}}{r_{i+1}}-\frac{q'_i}{r_i}\Bigr).
```

If $`s_i>0`$, worker $`i`$ ends blocked, $`y_i=y_{i+1}`$, so $`s_iq'_{i+1}=0`$. ∎

So blocking always lowers $`E`$; only a pair $`v_i>v_{i+1}`$ can raise it.

**Theorem 9.** Suppose $`v_{n-1}\lt v_n`$. For $`i\le n-2`$ let $`R_i=r_{i+1}+\dots+r_{n-1}`$ and

```math
M_i=\frac{(1+R_i)^2\,r_{n-1}}{1-r_{n-1}}+R_i^2+R_i .
```

If

```math
\sum_{i\le n-2,\;v_i>v_{i+1}}\Bigl(\frac1{r_{i+1}}-\frac1{r_i}\Bigr)M_i\lt1,\qquad\text{(7)}
```

the line balances itself from every start.

*Proof.* For $`1\le i\le n-1`$, with $`D_k=T_{k+1}-T_k`$, the formula for $`q'`$ gives

```math
z_i(k)=z_{i+1}(k+1)+r_{i+1}D_k-g_i(k).
```

For $`i=n-1`$ ($`z_n=0`$, $`r_n=1`$, $`g_{n-1}=s_{n-1}`$): $`D_k=z_{n-1}(k)+g_{n-1}(k)`$. Iterating for $`i\le n-2`$,

```math
z_i(k)=z_{n-1}(k+n-1-i)+\sum_{j=i+1}^{n-1}r_j\,[z_{n-1}+g_{n-1}](k+j-i-1)-\sum_{j=i}^{n-2}g_j(k+j-i).
```

Let $`|f|_K`$ be the square root of $`\sum_{k=0}^Kf(k)^2`$. All shifts are between 0 and $`n`$, so with $`N=K+n`$

```math
|z_i|_K\le(1+R_i)\,|z_{n-1}|_N+R_i\,|g_{n-1}|_N+\sum_{j=i}^{n-2}|g_j|_N .
```

Let $`A_N=\sum_{k=0}^N\bigl[(1/r_{n-1}-1)z_{n-1}(k)^2+\sum_{j=0}^{n-1}g_j(k)^2/r_{j+1}\bigr]`$. By the Cauchy–Schwarz inequality

```math
|z_i|_K^2\le\Bigl[\frac{(1+R_i)^2r_{n-1}}{1-r_{n-1}}+R_i^2+\sum_{j=i}^{n-2}r_{j+1}\Bigr]A_N=M_iA_N.\qquad\text{(8)}
```

Add (6) over $`k=0,\dots,K`$, drop the terms that are at most 0 (pairs $`i\le n-2`$ with $`v_i\le v_{i+1}`$, and the last sum), and write $`C\lt1`$ for the left side of (7):

```math
0\le E(K+1)\le E(0)-A_K+C\,A_{K+n}.
```

All quantities are bounded, so $`A_{K+n}\le A_K+\text{const}`$, and $`(1-C)A_K\le\text{const}`$ for all $`K`$. So $`z_{n-1}(k)\to0`$ and $`g_j(k)\to0`$ for all $`j`$, and by (8) $`z_i(k)\to0`$ for all $`i`$. So $`q_i-r_iT\to0`$; adding over $`i`$, $`1-(1+S)T\to0`$. So $`T\to T^*`$, $`q_i\to r_iT^*`$, $`x\to x^*`$. ∎

Without any pair $`v_i>v_{i+1}`$ the sum in (7) is empty: for $`v_1\le\dots\le v_{n-1}\lt v_n`$ the theorem gives balance from every start (for $`v_1\lt\dots\lt v_n`$ this is the 1996 theorem; the proof here is different). (7) is an open condition, so small violations of the order are tolerated. That some small violations are harmless may well follow from [BE96] by continuity; what is offered here is the explicit inequality. An example not covered by Theorem 7: (51, 50, 80, 100), left side of (7) = 0.947, the first three add up to $`1.81\,v_n`$. Neither theorem contains the other: (14, 2, 1, 20) satisfies Theorem 7 only.

### 5c. Speeds in non-decreasing order, ties allowed (a remark)

If $`v_1\le\dots\le v_n`$ nobody is ever blocked and the gaps follow a Markov chain: $`q'_1=r_1q_n`$, $`q'_{i+1}=q_i+(r_{i+1}-r_i)q_n`$. From state $`n`$ one goes to state 1 with probability $`r_1`$ and to $`i+1`$ with probability $`r_{i+1}-r_i`$; from $`i\lt n`$ to $`i+1`$. The chain is irreducible and its loop lengths are $`n`$ and $`n-i`$ for those $`i`$ with $`v_i\lt v_{i+1}`$. So the line balances from every start if and only if $`n`$ and all $`i`$ with $`v_i\lt v_{i+1}`$ have no common factor. Example: (1, 1, 2, 2) has $`v_1\lt v_4`$ and does not balance.

This is known mathematics. By Lemma 2 the question is when a polynomial with positive non-decreasing coefficients has a root on the unit circle. That is the equality case of the Eneström–Kakeya theorem (Hurwitz; N. Anderson, E. B. Saff and R. S. Varga, [Linear Algebra Appl. 28 (1979), 5–16](https://doi.org/10.1016/0024-3795%2879%2990113-7)).

### 5c′. Only the first worker out of order

**Theorem 14.** Let $`n\ge3`$, $`v_2\le v_3\le\dots\le v_n`$ and $`v_1(v_1-v_2)\lt v_2(v_n-v_{n-1})`$. Then all roots of $`p`$ are inside the unit circle and the line balances from every start.

(The condition is sufficient, not necessary. Without it the root test is not enough: (8, 1, 38, 38, 40) of Theorem 12 has 56 on the left and 2 on the right.)

*Proof.* Take $`v_n=1`$. Put $`d=r_1-r_2`$ and $`c_i=r_{i+1}-r_i\ge0`$ for $`2\le i\le n-1`$, so $`\sum c_i=1-r_2`$.

*Case $`v_1\le v_2`$.* The speeds do not decrease, so Section 5c decides. If $`v_1\lt v_2`$, $`i=1`$ is a rise. If $`v_1=v_2`$ the condition says $`v_{n-1}\lt v_n`$, so $`i=n-1`$ is a rise. In both cases $`n`$ and the rises have no common factor.

From here on $`d>0`$. The condition reads $`g:=c_{n-1}-r_1d/r_2>0`$.

*Roots.* $`(z-1)p(z)=z^n-\sum_{i=2}^{n-1}c_iz^i-(r_1-dz)`$. Let $`z`$ be a root of $`p`$ with $`|z|=1`$, $`\omega`$ its angle, and $`m=d/r_1\lt1`$. Multiply by $`z^{-n}`$ and take real parts:

```math
1\le c_{n-1}\cos\omega+\sum_{i=2}^{n-2}c_i+r_1\,|1-mz| .
```

Since $`1=\sum c_i+r_1(1-m)`$, this gives

```math
c_{n-1}(1-\cos\omega)\le r_1\bigl(|1-mz|-(1-m)\bigr)=\frac{2r_1m(1-\cos\omega)}{|1-mz|+1-m}\le\frac{r_1d}{r_2}\,(1-\cos\omega),
```

because $`|1-mz|^2-(1-m)^2=2m(1-\cos\omega)`$, $`|1-mz|\ge1-m`$ and $`1-m=r_2/r_1`$. As $`g>0`$, $`\cos\omega=1`$ and $`z=1`$; but $`p(1)>0`$. So $`p`$ has no root on the circle. Lower $`v_1`$ continuously to $`v_2`$: $`v_1(v_1-v_2)`$ goes down, the condition stays true, no root crosses the circle, and at $`v_1=v_2`$ all roots are inside by the first case. (There nobody is ever blocked, so the map is one affine map on all starts, and convergence from every start puts all its eigenvalues inside the circle.)

*Set-up.* For $`i\ge2`$, $`x_i+r_iT\le x_{i+1}+r_{i+1}T`$, so only worker 1 can be blocked. Let $`s_k\ge0`$ be the loss of worker 1 on item $`k`$ and $`w_k=y_2-y_1\ge0`$ at the end of item $`k`$. Then $`s_kw_k=0`$. For $`k\ge1`$, $`x_2(k)=r_1T_{k-1}-s_{k-1}`$, so

```math
w_k=l_k+s_k-s_{k-1},\qquad l_k=r_1T_{k-1}-dT_k.\qquad\text{(11)}
```

$`w_k`$ is the gap $`x_3-x_2`$ at start $`k+1`$ (with $`x_{n+1}=1`$). It becomes the last gap, $`1-x_n=T`$, after $`n-2`$ more items and grows by $`c_iT`$ on the way, $`i=2,\dots,n-1`$:

```math
T_{k+n-1}=\sum_{i=2}^{n-1}c_iT_{k-1+i}+w_k.\qquad\text{(12)}
```

Multiply (11) by $`w_k`$:

```math
w_k^2=w_kl_k-w_ks_{k-1}\le w_kl_k.\qquad\text{(13)}
```

*Energy.* Let $`e_k=T_k-T^*`$, $`W_k=w_k-r_2T^*`$, $`L_k=l_k-r_2T^*=r_1e_{k-1}-de_k`$, and $`D=\sum(T_{k+1}-T_k)^2`$. All sums over $`k`$ run over $`1\le k\le K`$, and $`\lesssim`$ and $`\simeq`$ mean "up to an amount that is bounded for all $`K`$". Everything is bounded, so a shift of the index costs only a bounded amount.

* $`W_k^2-W_kL_k=w_k(w_k-l_k)-r_2T^*(w_k-l_k)`$. The first part is at most 0 by (13), the second telescopes by (11). So $`\sum W^2\lesssim\sum WL\le\frac12(\sum W^2+\sum L^2)`$, hence $`\sum W^2\lesssim\sum L^2`$.
* $`\sum L^2\simeq(r_1-d)^2\sum e^2+r_1dD=r_2^2\sum e^2+r_1dD`$, because $`2e_{k-1}e_k=e_{k-1}^2+e_k^2-(e_k-e_{k-1})^2`$.
* By (12), $`e_{k+n-1}`$ is the weighted mean of the $`e_{k-1+i}`$ (weights $`c_i`$) and of $`W_k/r_2`$ (weight $`r_2`$); the weights add up to 1. The square of a mean is the mean of the squares minus the variance:

```math
e_{k+n-1}^2=\sum_ic_ie_{k-1+i}^2+\frac{W_k^2}{r_2}-\sum_ic_i(e_{k-1+i}-e_{k+n-1})^2-r_2\Bigl(\frac{W_k}{r_2}-e_{k+n-1}\Bigr)^2 .
```

Add up over $`k`$ and keep only $`i=n-1`$ in the first subtracted sum:

```math
r_2\sum e^2\lesssim\frac1{r_2}\sum W^2-c_{n-1}D-r_2\sum_k\Bigl(\frac{W_k}{r_2}-e_{k+n-1}\Bigr)^2 .
```

Insert $`\sum W^2\lesssim r_2^2\sum e^2+r_1dD`$. The terms $`r_2\sum e^2`$ cancel, and $`gD+r_2\sum_k(W_k/r_2-e_{k+n-1})^2`$ is bounded for all $`K`$. So $`T_{k+1}-T_k\to0`$ and $`w_k-r_2T_k\to0`$.

*End.* Let $`t`$ be a limit point of $`T_k`$. Over any fixed number of items around such $`k`$, $`T\to t`$ and $`w\to r_2t`$. If $`t>0`$, then $`w>0`$ there, so $`s=0`$, nobody is blocked, and after $`n`$ items the gaps are close to $`r_1t,\dots,r_{n-1}t,t`$. They add up to 1, so $`t=T^*`$. If $`t=0`$, then gap 1 is at most $`r_1T\to0`$, gap 2 tends to 0, and gap $`i+1`$ equals the old gap $`i`$ plus $`c_iT`$ and tends to 0; but the gaps add up to 1, which is impossible. So $`T_k\to T^*`$ and $`x\to x^*`$. ∎

### 5d. A condition that rules balance out, for every n

If $`v_i\ge v_1+v_n`$ for all $`2\le i\le n-1`$ ($`n\ge3`$), the cycle of Theorem 4 exists (the proof for $`q=h`$ only needs $`r_iT=r_i/(1+r_1)\ge1`$), so the line does not balance from every start. Theorem 13(a) gives further lines of this kind.

## 6. Four workers

Scale $`v_4=1`$ and write $`a=v_3`$, $`b=v_2`$, $`c=v_1`$. For $`n=4`$ the root condition of Lemma 2 (roots of $`z^3+az^2+bz+c`$ inside the unit circle, $`a,b,c>0`$) is, by the Schur–Cohn/Jury test,

```math
c\lt1,\qquad a+c\lt1+b,\qquad|b-ac|\lt1-c^2.\qquad\text{(J)}
```

**Recurrence.** Let $`c\le\min(a,b)`$ and $`c\lt1`$. Worker 1 is never blocked: the free endpoint $`cT`$ is at most $`\min(x_2+bT,x_3+aT,1)=y_2`$. So $`x_2(k)=cT_{k-1}`$ for $`k\ge1`$, and for $`k\ge2`$ we have $`x_3(k)=\min(1-T_k,\,cT_{k-2}+bT_{k-1})`$ and

```math
T_{k+1}=\max\bigl(0,\;(1-a)T_k,\;1-aT_k-bT_{k-1}-cT_{k-2}\bigr).\qquad\text{(9)}
```

Put $`s_k=T_{k+1}+aT_k+bT_{k-1}+cT_{k-2}-1=e_{k+1}+ae_k+be_{k-1}+ce_{k-2}\ge0`$, with $`e_k=T_k-T^*`$.

**Lemma Q (sums of quadratic forms).** Let $`q(e_{k-N},\dots,e_{k+N})=\sum q_{ij}e_{k+i}e_{k+j}`$ have real coefficients and let $`\Sigma(\omega)=\sum q_{ij}\cos((i-j)\omega)`$. If $`\Sigma(\omega)\ge g(1-\cos\omega)`$ for all $`\omega`$, with $`g>0`$, and $`e_k`$ is bounded, then

```math
\sum_{k\le m}q(e_{k-N},\dots,e_{k+N})\ge\frac g2\sum_{k\le m}(e_{k+1}-e_k)^2-\text{const}\qquad\text{for all }m.
```

*Proof.* The sums of $`e_{k+i}e_{k+j}`$ and of $`e_ke_{k+|i-j|}`$ over $`k\le m`$ differ by a bounded amount. So up to a bounded amount the sum depends only on the numbers $`\sum_{|i-j|=l}q_{ij}`$, that is on $`\Sigma`$. By the theorem of Fejér and Riesz $`\Sigma(\omega)-g(1-\cos\omega)=|r(e^{i\omega})|^2`$ for a real polynomial $`r`$, and $`|r|^2`$ is the $`\Sigma`$ of the form $`(\sum_ir_ie_{k+i})^2\ge0`$, while $`1-\cos\omega`$ is the $`\Sigma`$ of $`(e_{k+1}-e_k)^2/2`$. ∎

**Theorem 10 ($`v_3\ge v_4`$ and $`v_2\ge v_1`$).** Let $`v_3\ge v_4`$ and $`v_2\ge v_1`$. The balanced point is stable and reached from every start if and only if (J) holds (all roots of $`p`$ inside the unit circle) and $`\min(v_2,v_3)\lt v_1+v_4`$.

*Proof.* *Only if.* Lemma 2 for (J); if $`v_2,v_3\ge v_1+v_4`$ the cycle of Section 5d exists.

*If.* $`a\ge1`$, $`b\ge c`$, $`c\lt1`$, so (9) holds and $`(1-a)T_k\le0`$ can be dropped: $`T_{k+1}=\max(0,1-aT_k-bT_{k-1}-cT_{k-2})`$, $`s_k\ge0`$, $`T_{k+1}\ge0`$, $`s_kT_{k+1}=0`$. Hence for $`h_1,h_2,h_3\ge0`$

```math
s_k\,\bigl[h_1(T_{k+1}-T_k)+h_2(T_{k+1}-T_{k-1})+h_3(T_{k+1}-T_{k-2})\bigr]\le0.\qquad\text{(10)}
```

The left side is a quadratic form in $`e_{k+1},\dots,e_{k-2}`$. With $`P(z)=1+az+bz^2+cz^3`$, $`z=e^{i\omega}`$, its function $`\Sigma`$ is the real part of $`\sum_lh_lP(z)(1-z^{-l})`$. Put $`y=1+2\cos\omega`$, which runs through $`[-1,3]`$. A computation gives $`\Sigma=(1-\cos\omega)(h_1m_1+h_2m_2+h_3m_3)`$ with

```math
\begin{aligned}
m_1&=1-a+c+(c-b)y-cy^2,\\
m_2&=1-b+c+(1-b)y-cy^2,\\
m_3&=(1-c)y^2-(b-a)y=y(m_2-m_1).
\end{aligned}
```

*Claim: there are $`h_1,h_2,h_3\ge0`$ with $`h_1m_1+h_2m_2+h_3m_3\ge g>0`$ on $`[-1,3]`$.* If not, the convex hull of the curve $`(m_1,m_2,m_3)(y)`$, $`-1\le y\le3`$, a compact convex set, would meet the set of points with all coordinates at most 0 (otherwise separate the two sets; the separating vector has no negative entry because the second set is a cone). So there would be a probability distribution of $`y`$ on $`[-1,3]`$ with averages of $`m_1,m_2,m_3`$ all at most 0. Let $`t`$ be the average of $`y`$ and $`Q`$ the average of $`y^2`$, so $`Q\ge t^2`$ and $`t\ge-1`$:

* (i) $`1-a+c+(c-b)t\le cQ`$,
* (ii) $`1-b+c+(1-b)t\le cQ`$,
* (iii) $`(1-c)Q\le(b-a)t`$.

*$`t=0`$:* (iii) gives $`Q=0`$, then (i) and (ii) give $`a\ge1+c`$ and $`b\ge1+c`$. Excluded.

*$`t>0`$:* (iii) gives $`b>a`$ and $`t^2\le Q\le(b-a)t/(1-c)`$, so $`t\le(b-a)/(1-c)`$. Now $`a=\min(a,b)\lt1+c`$. Insert (iii) in (i) and multiply by $`1-c`$:

```math
0\lt(1+c-a)(1-c)\le t\,\bigl[(b-c)(1-c)+c(b-a)\bigr]=tN,\qquad N=b-c+c^2-ac.
```

(J) says $`b\lt1-c^2+ac`$, that is $`N\lt1-c`$, and also $`b-a\lt(1+c-a)(1-c)`$. So $`N>0`$ and $`tN\le(b-a)N/(1-c)\lt b-a\lt(1+c-a)(1-c)`$. Contradiction.

*$`t\lt0`$:* put $`r=-t`$. (iii) gives $`a>b`$ and $`r^2\le Q\le Gr`$ with $`G=(a-b)/(1-c)`$, so $`r\le G`$; and $`G\lt1`$ by $`a+c\lt1+b`$. Now $`b=\min(a,b)\lt1+c`$. (ii) gives

```math
0\lt1-b+c\le(1-b)r+cQ\le r(1-b+cG).
```

So $`1-b+cG>0`$ and the right side is at most $`G(1-b+cG)\lt1-b+cG\lt1-b+c`$. Contradiction. The claim is proved.

By Lemma Q and (10), $`\sum(T_{k+1}-T_k)^2\lt\infty`$. So $`T_{k+1}-T_k\to0`$, and every limit point $`t`$ of $`T_k`$ satisfies $`t=\max(0,1-(a+b+c)t)`$, that is $`t=T^*`$. So $`T_k\to T^*`$, $`x_4\to x^*_4`$, $`x_2=cT_{k-1}\to x^*_2`$, $`x_3\to\min(1-T^*,(b+c)T^*)=x^*_3`$. ∎

**Theorem 11 (one exchange in the increasing order).** Let $`v_3\lt v_2\le v_4`$ and $`v_1\le\frac89v_3`$. Then the line balances from every start.

More generally, if $`v_1\le v_3\lt v_2`$, $`v_3\lt v_4`$ and $`v_1\lt v_4`$, and if the cubic

```math
K(x)=a^2+ab-ac-a-2b+2+(2ab+2ac+2a-6c)x+4(b+ac)x^2+8cx^3
```

is positive on $`[-1,1]`$, then the line balances from every start.

*Proof.* Now $`c\le a\lt1`$, $`c\le b`$, so (9) holds. Since $`a\lt1`$ the 0 in (9) can be dropped, and with $`u_k=T_{k+1}-(1-a)T_k`$: $`s_k\ge0`$, $`u_k\ge0`$, $`s_ku_k=0`$. So $`s_k(u_k-u_{k+1})\le0`$. For this form $`\Sigma(\omega)`$ is the real part of $`P(z)(1-(1-a)z^{-1})(1-z)`$, which equals $`(1-\cos\omega)K(\cos\omega)`$. If $`K>0`$ on $`[-1,1]`$, Lemma Q gives $`T_{k+1}-T_k\to0`$; a limit point $`t`$ satisfies $`t=\max((1-a)t,1-(a+b+c)t)`$ and $`t\ge0`$, so $`t=T^*`$; end as before.

For the first statement we show $`K>0`$ when $`0\lt a\lt1`$, $`a\lt b\le1`$, $`0\lt c\le8a/9`$. $`K`$ has degree one in $`b`$ and in $`c`$ and no product $`bc`$, so at fixed $`x`$ and $`c`$ it is a weighted mean of its values at $`b=a`$ (weight $`(1-b)/(1-a)`$) and $`b=1`$.

* $`b=1`$: with $`u=a+2x`$, $`K=u^2+c[pu+a(2-a)]`$, $`p=4x^2-3+a`$. $`|p|\le3-a`$ on $`[-1,1]`$. As a quadratic in $`u`$ this is positive if $`cp^2\lt4a(2-a)`$. And $`c(3-a)^2\lt4a(2-a)`$ because $`4(2-a)/(3-a)^2=1-((1-a)/(3-a))^2>8/9`$.
* $`b=a`$: $`K`$ is a weighted mean of the values at $`c=0`$ and $`c=a`$.
  * $`c=0`$: $`4ax^2+2a(1+a)x+2a^2-3a+2`$ has discriminant $`4a(a-1)(a^2-5a+8)\lt0`$, so it is positive.
  * $`c=a`$: $`K=(1-a)(2-a)+4ax\,h(x)`$, $`h=2x^2+(1+a)x-(1-a)`$. $`h`$ is convex, $`h(-1)=0`$, $`h(0)\lt0`$, so $`h\le0`$ and $`xh\ge0`$ on $`[-1,0]`$. For $`x>0`$, $`4axh\ge4a[(1+a)x^2-(1-a)x]\ge-a(1-a)^2/(1+a)`$, and $`a(1-a)\lt(2-a)(1+a)`$. So $`K>0`$.

Both ends are positive, so $`K>0`$. ∎

(The bound 8/9 can be replaced by the slightly larger $`1-((1-a)/(3-a))^2`$, strictly. For $`v_1`$ closer to $`v_3`$ and $`v_2`$ close to $`v_4`$ this multiplier fails. If $`v_1=v_3`$ and $`v_2=v_4`$ the polynomial is $`(z^2+1)(z+a)`$ up to a factor, so by Lemma 2 the line does not balance from every start. An example is (1, 2, 1, 2): the start $`(0,1/6,29/60,19/30)`$ returns after 4 items, nobody is ever blocked, and the balanced point is $`(0,1/6,1/2,2/3)`$. Elsewhere in $`v_1\le v_3\lt v_2\le v_4`$ no failure of balance is known.)

If $`v_1\le v_2\le v_3\le v_4`$, Section 5c decides.

**Theorem 12 (the two conditions of Theorem 10 are not enough in general).** The following lines pass the root test, so their balanced point is stable, and the four-worker lines have $`\min(v_2,v_3)\lt v_1+v_4`$. Each line has an attracting cycle with lower output. No item of these cycles is finished in time 0.

* $`v=(16,32,18,31)`$: period 4, start $`(0,35152,154128,407082)/727405`$, output $`1454810/1467707=0.9912`$ of the best.
* $`v=(33,28,4,48)`$, *last worker strictly the fastest*: period 5, start $`(0,\,27951/105148,\,13552/26287,\,15631/26287)`$, output $`2102960/2103721=0.99964`$ of the best.

In both, worker 2 is blocked by worker 3 on two items in a row, and nobody is blocked on the other items. Two lines of five workers:

* $`v=(4,1,9,8,10)`$, last worker strictly the fastest: period 3, start $`(0,8,21,37,75)/135`$, output $`405/416=0.9736`$ of the best. Worker 1 is blocked by worker 2 on two of the three items.
* $`v=(8,1,38,38,40)`$, where $`v_2\le v_3\le v_4\le v_5`$, so that only worker 1 can ever be blocked: period 3, start $`(0,41,41,393,541)/781`$, output $`2343/2375=0.9865`$ of the best. Worker 1 is blocked on the first and the third item.

[BBE99] remarks that for more than three workers a fastest last worker is not enough, and prints no example. The point here is that (33, 28, 4, 48), (4, 1, 9, 8, 10) and (8, 1, 38, 38, 40) also pass the root test. In (16, 32, 18, 31) the last worker is not the fastest.

*Proof.* Exact rational computation ([check_four.py](checks/check_four.py)): the start returns to itself after the stated number of items; all blocking decisions on the way are strict, so nearby starts have the same pattern and the return map is linear there; a power of its matrix has norm below 1. So the cycle attracts an open set. The root test is done with the exact Schur–Cohn recursion. The strict inequalities also hold for nearby speeds. ∎

So for four workers the exact set of speeds that balance from every start is not given by the root test together with the comparison of $`v_2,v_3`$ with $`v_1+v_4`$. For four workers we found extra cycles of this kind only very close to the edge of the root region (largest root above 0.998 in size). That sentence rests on search programs that are not published here. For five workers it is not so: (1, 7, 20, 25, 12) has largest root 0.79, $`v_2\lt v_1+v_5`$, and the attracting cycle of Theorem 13 with $`57/65=0.877`$ of the best output.

## 7. What was checked by program

All programs are in [checks/](checks/). "Exact" means whole-number fractions without rounding.

| Program | Checks | Arithmetic |
|---|---|---|
| [check_identities.py](checks/check_identities.py) | both energies of Section 2; identity (6) for n = 3, 4, 5, 6 | symbolic |
| [check_model.py](checks/check_model.py) | its own event-by-event model of the line: recurrence (3), energies, the cycles of "only if" cases 1 and 2; in case 3 a constant quantity on 12 lines; case 4 by hand only; the family of Theorem 4 for n = 4 to 12 with output and attraction (root test for n up to 9); the path formula; Corollary 3 (a), (d), the bound on V in (c) and the converse ((b) and the single bounds in (c) by hand only); Theorem 7 on 400 random lines | exact; runs to balance are rounded to 40 digits |
| [check_energy.py](checks/check_energy.py) | identity (6) on real orbits; bound (8) attacked by hill climbing in 5,624 exact runs, largest quotient 0.80 of the bound; condition (7) on random lines; the values of (7) for five lines | exact |
| [check_four.py](checks/check_four.py) | the formulas for m₁, m₂, m₃ and K; recurrence (9); the cycles of Theorem 12 (output, blocking pattern, no item in time 0, attraction); 120 lines of Theorems 10 and 11 | exact, except two scans marked float and the 120 runs to balance, which are rounded to 40 digits, stop within 1e-9 of balance and leave out lines close to the edge of (J) |
| [check_second.py](checks/check_second.py) | Theorem 13 on 1,000 random lines, n = 2 to 10, all j (40 of them have n = 2, the trivial case outside the theorem), with period, output and time-0 items; part (b) on 336 lines; one stable line of part (c) for each n = 5 to 10 (root test for n up to 8); (1, 7, 20, 25, 12); the start of (1, 2, 1, 2) | exact |
| [check_first_worker.py](checks/check_first_worker.py) | Theorem 14: identities (11), (12), inequality (13), the root test, and that only worker 1 is blocked, on 1,500 random lines, n = 3 to 8, ties included; with the condition reversed the same tests find lines that fail | exact |
| [check_table.py](checks/check_table.py) | the first table of trapped lines in the README: cycle, root test and ratio bounds; every printed cell is compared with the computed one | exact |
| [check_page.py](checks/check_page.py) | the small example and the other numbers of the README with a second model of the line ([line_paths.py](checks/line_paths.py)), written later and without code from the programs above; random lines of Theorems 7, 9 and 14 followed to balance; random cycles of Theorem 13; two counts of CONJECTURES.md | cycles exact; runs to balance are rounded to 40 digits; sizes of roots in floating point |
| [draw_picture.py](checks/draw_picture.py) | computes the picture and compares it with the file | paths exact, drawing coordinates rounded |
| [slow_six.cpp](checks/slow_six.cpp) | six four-worker lines that had not settled after 4,000 items in our search: all satisfy $`v_1+v_2+v_3\lt v_4`$ (Theorem 7) and all come within 1e-10 of balance (slowest 683,609 items) | floating point, "long double" (64 or 113 bits, by machine) |

Random runs test the theorems. They do not replace the proofs. Search programs that were used to find the examples are not published. No proof above rests on them.
