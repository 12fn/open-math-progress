# The overshoot threshold of a delayed controller: proof of Conjecture 3.3 of arXiv:2508.07268

> **Status (23 December 2026): AI-generated, no human review.** Written by an AI agent (Claude). Read line by line by two AI referees in separate sessions, the second on another machine with programs of its own. Both found the proof sound. Their corrections (one false remark, otherwise wording and scope) are applied, and a further AI session read the corrected text. All sessions used the same model family. Nothing here is in Lean.

[Back to the page](README.md)

**Setting.** Let $`\beta\ge1`$, written $`b`$ below, and $`w>0`$. The model is $`u=wt`$ on $`[0,1]`$ and $`u'(t)=w\lvert1-u(t-1)\rvert^b`$ for $`t\ge1`$. Put $`v=1-u`$, and $`v=1`$ on $`[-1,0]`$. Then (on $`[0,1]`$ this says $`v'=-w`$)

```math
v'(t)=-w\,\lvert v(t-1)\rvert^b\quad(t>0),\qquad v=1\ \text{on}\ [-1,0].\qquad\text{(1)}
```

The solution is found interval by interval. It is $`C^1`$ on $`(0,\infty)`$ and never increases. "$`w`$ overshoots" means that $`v(T)\le0`$ for some $`T`$.

Conjecture 3.3 has three parts. (i) Overshoot for $`w\in(g,1)`$. (ii) No overshoot for $`w\in(0,g]`$, with $`u\to1`$. (iii) The comparison properties, for all $`t>0`$:

* (3.7): $`w<\tilde w`$ implies $`u_w(t)<u_{\tilde w}(t)`$;
* (3.9): $`b<c`$ implies $`u_{b,g(b)}(t)<u_{c,g(c)}(t)`$.

All three are proved here for every $`b\ge1`$ (Theorems 1, 2 and 3, with Lemmas 1 to 4). Theorems 4 to 8 go further.

**Two basic facts.**

**(F1)** If $`v>0`$ on $`[-1,T)`$ and $`v(T)=0`$, then $`v'(t)=-wv(t-1)^b<0`$ on $`(0,T+1)`$. So $`v<0`$ on $`(T,T+1]`$, and $`v<0`$ for all $`t>T`$, since $`v`$ never increases. So $`T`$ is the only zero, $`u<1`$ before $`T`$ and $`u>1`$ after it. (This is contained in Theorem 3.2 of the paper.)

**(F2)** If $`v>0`$ for ever, $`v`$ decreases to a limit $`L\ge0`$ and $`v'\to-wL^b`$. A limit $`L>0`$ would send $`v`$ to $`-\infty`$. So $`v\to0`$, and by integration $`v(t)=w\int_{t-1}^\infty v(s)^b\,ds`$ for $`t\ge0`$.

## 1. Comparing speeds at equal height: property (3.7)

**Theorem 1.** Let $`G_1,G_2:[0,\infty)\to[0,\infty)`$ be continuous, $`G_i(0)=0`$, $`G_1`$ non-decreasing, and $`0<G_1(x)<G_2(x)`$ for $`x>0`$. Let $`\psi:[-1,0]\to(0,\infty)`$ be continuous and non-increasing with $`\psi(0)=1`$. Let $`v_i'(t)=-G_i(\lvert v_i(t-1)\rvert)`$ for $`t>0`$ and $`v_i=\psi`$ on $`[-1,0]`$. Then $`v_2(t)<v_1(t)`$ for **every** $`t>0`$. If $`v_1`$ reaches 0 at time $`T_1`$, then $`v_2`$ reaches 0 at some $`T_2<T_1`$.

*Proof.* As in (F1), $`v_i`$ has at most one zero $`T_i`$ (put $`T_i=\infty`$ if there is none). It is strictly decreasing on $`[0,T_i+1)`$, because $`v_i(t-1)>0`$ there. Let $`l_i=v_i(T_i+1)<0`$ if $`T_i<\infty`$, and $`l_i=\lim v_i`$ otherwise. In the second case $`l_i=0`$, by the argument of (F2).

For a level $`x\in(l_i,1]`$ let $`t_i(x)`$ be the time with $`v_i(t_i(x))=x`$. Let $`H_i(x)=v_i(t_i(x)-1)>0`$ be the delayed value, and $`S_i(x)=G_i(H_i(x))>0`$ the speed at that level. All are continuous, $`t_i(1)=0`$ and $`dt_i/dx=-1/S_i`$.

*Claim: $`S_1<S_2`$ on $`(\max(l_1,l_2),1]`$.* At $`x=1`$ both delayed values are $`\psi(-1)`$, and $`G_1<G_2`$. If the claim fails, let $`x_0<1`$ be the largest level with $`S_1(x_0)=S_2(x_0)`$. On $`(x_0,1]`$ we have $`S_1<S_2`$, so for $`x_0\le x<y\le1`$

```math
t_2(x)-t_2(y)=\int_x^y\frac{d\xi}{S_2}<\int_x^y\frac{d\xi}{S_1}=t_1(x)-t_1(y).\qquad\text{(2)}
```

With $`y=1`$ this gives $`t_2(x_0)<t_1(x_0)`$. We show $`H_2(x_0)\ge H_1(x_0)`$.

* If $`t_1(x_0)\le1`$, then $`H_1(x_0)=\psi(t_1(x_0)-1)\le\psi(t_2(x_0)-1)=H_2(x_0)`$, since $`\psi`$ is non-increasing.
* If $`t_1(x_0)>1`$, let $`y=H_1(x_0)`$. This is a level in $`(x_0,1)`$, reached by $`v_1`$ at time $`t_1(x_0)-1`$. By (2), $`v_2`$ needs less than one time unit from $`y`$ to $`x_0`$, so $`t_2(x_0)-1<t_2(y)`$. Hence $`v_2(t_2(x_0)-1)\ge y`$ if $`t_2(x_0)\ge1`$. If $`t_2(x_0)<1`$, then $`H_2(x_0)=\psi(t_2(x_0)-1)\ge1>y`$.

So $`S_1(x_0)=G_1(H_1)\le G_1(H_2)<G_2(H_2)=S_2(x_0)`$, a contradiction. The claim holds, and with it $`t_2(x)<t_1(x)`$ for $`\max(l_1,l_2)<x<1`$.

*Crossing.* Let $`T_1<\infty`$. If $`T_2=\infty`$, then $`l_2=0`$ and $`t_2(x)<t_1(x)<T_1`$ for all $`x\in(0,1)`$, so $`v_2(T_1)\le0`$, a contradiction. So $`T_2<\infty`$, both $`l_i<0`$, and the level $`x=0`$ gives $`T_2<T_1`$.

*$`l_2\le l_1`$ if $`T_1<\infty`$.* Otherwise $`l_1<l_2<0`$. Let $`x`$ decrease to $`l_2`$. Then $`t_2(x)\to T_2+1`$, $`H_2(x)\to0`$ and $`S_2(x)\to0`$, while $`S_1(x)\to S_1(l_2)>0`$. This contradicts $`S_1<S_2`$.

*All times.* Let $`t>0`$.

* **(a)** $`t<T_2+1`$ (any $`t`$ if $`T_2=\infty`$; then $`T_1=\infty`$). Put $`x=v_1(t)<1`$. If $`x>l_2`$, then $`x`$ is a level of both solutions (as $`t<T_1+1`$), and $`t_2(x)<t_1(x)=t`$ gives $`v_2(t)<x`$. The case $`x\le l_2`$ does not occur: if $`T_2=\infty`$, then $`T_1=\infty`$, $`l_2=0`$ and $`x=v_1(t)>0`$; if $`T_2<\infty`$, then $`x\le l_2<0`$ gives $`T_1<\infty`$ and $`l_1<x\le l_2`$ (as $`t<T_2+1<T_1+1`$), against $`l_2\le l_1`$.
* **(b)** $`T_2+1\le t\le T_1+1`$. If $`T_1=\infty`$, then $`v_2(t)<0<v_1(t)`$. Otherwise $`v_1(t)\ge l_1\ge l_2\ge v_2(t)`$. For $`t<T_1+1`$ the first inequality is strict. For $`t=T_1+1>T_2+1`$ the last one is, since $`v_2'<0`$ after $`T_2+1`$.
* **(c)** $`t>T_1+1`$. By induction on unit intervals let $`v_2<v_1`$ hold on $`(0,t-1]`$. For $`s\in(T_1+1,t]`$ we have $`v_2(s-1)<v_1(s-1)<0`$, so $`(v_1-v_2)'(s)=G_2(\lvert v_2(s-1)\rvert)-G_1(\lvert v_1(s-1)\rvert)>0`$, and $`v_1-v_2`$ stays positive. ∎

With $`G_i(x)=w_ix^b`$, $`w_1<w_2`$ and $`\psi=1`$ this is **(3.7), for all $`b>0`$ and all $`t>0`$, also after the overshoot**.

## 2. The threshold: parts (i) and (ii)

**Lemma 1.** For $`b\ge1`$, $`w\le1/\mathrm e`$ does not overshoot.

*Proof.* While $`v>0`$ let $`q=-v'/v`$, and $`q=0`$ before 0. Then $`q(t)=wv(t-1)^b/v(t)\le wv(t-1)/v(t)=w\exp(\int_{t-1}^tq)`$, and $`q(0+)=w<1`$. Were $`v`$ not positive for ever, $`q`$ would be unbounded. So there would be a first $`t`$ with $`q(t)=1`$. There $`\int_{t-1}^tq<1`$ and $`q(t)<w\mathrm e\le1`$, a contradiction. ∎

**Lemma 2.** For $`b\ge1`$, $`w=b/(b+1)`$ overshoots.

*Proof.* Put $`B=b+1`$. On $`[1,2]`$, $`v(1+s)=1-w-(1-(1-ws)^B)/B`$. For $`w=1-1/B`$ this is $`v(1+s)=(1-ws)^B/B>0`$, and $`v(2)=B^{-B-1}`$. If there were no overshoot, (F2) would give

```math
v(2)>w\int_1^2v^b=B^{-b}\int_{1/B}^1x^{Bb}\,dx=\frac{B^{-b}(1-B^{-N})}{N},\qquad N=Bb+1=B^2-B+1.
```

This says $`N>B^2(1-B^{-N})`$, that is, $`B^{2-N}>B-1`$. But $`B\ge2`$ gives $`N\ge3`$ and $`B^{2-N}\le1/2<1\le B-1`$. ∎

**Theorem 2 (parts (i) and (ii)).** For $`b\ge1`$ there is a unique $`g=g(b)`$ with $`1/\mathrm e\le g<b/(b+1)`$ such that $`w`$ overshoots if and only if $`w>g`$. For $`w>g`$ there is one crossing time $`T^*`$, with $`u<1`$ before and $`u>1`$ after it. For $`w\le g`$, $`u<1`$ for ever and $`u\to1`$. Also $`g(1)=1/\mathrm e`$.

*Proof.* Let $`O`$ be the set of gains that overshoot. By Theorem 1, a gain larger than a gain in $`O`$ is in $`O`$. The set is open: at the crossing $`v'(T)=-wv(T-1)^b<0`$, so $`v(T+1/2)<0`$, and $`v(T+1/2)`$ depends continuously on $`w`$. By Lemmas 1 and 2, $`O=(g,\infty)`$ with $`1/\mathrm e\le g<b/(b+1)`$. The rest is (F1) and (F2).

*The case $`b=1`$ (classical).* Let $`v>0`$ for ever. Then $`v(t-1/2)\ge w\int_{t-3/2}^{t-1}v\ge(w/2)v(t-1)`$ for $`t\ge2`$. Used twice, this gives $`v(t-1)\le(4/w^2)v(t)`$. So $`q=wv(t-1)/v(t)`$ is bounded, and $`q\ge w`$. Let $`m=\liminf q`$, $`0<m<\infty`$. From $`q(t)=w\exp(\int_{t-1}^tq)`$ we get $`m\ge w\mathrm e^m\ge w\mathrm e\,m`$, so $`w\le1/\mathrm e`$. ∎

*A shorter route.* The conjecture asks only for $`g\in(0,1)`$, and then Lemma 2 is not needed. For $`w=1`$ we have $`v(1)=0`$, so $`1\in O`$. As $`O`$ is open, $`g<1`$. Lemma 2 gives the sharper bound $`g<b/(b+1)`$.

## 3. The threshold solution as a largest fixed point: property (3.9)

For measurable $`q:[-1,\infty)\to[0,\infty]`$ with $`q=0`$ on $`[-1,0)`$ define, for $`t\ge0`$,

```math
(N_bq)(t)=\left(\int_0^\infty\exp\Big(-b\int_{t-1}^{t-1+s}q(r)\,dr\Big)ds\right)^{-1}\qquad(1/\infty=0,\ 1/0=\infty),
```

and $`N_bq=0`$ on $`[-1,0)`$. The formula shows at once:

```math
q\le p\ \text{and}\ b\le c\quad\Longrightarrow\quad N_bq\le N_cp.\qquad\text{(3)}
```

**Lemma 3.** (a) If $`w`$ does not overshoot, let $`q=-v'/v`$ on $`(0,\infty)`$, $`q(0)=w`$ (the right-hand limit) and $`q=0`$ on $`[-1,0)`$. Then $`q=N_bq`$. (b) If $`q=N_bq`$, $`q`$ is locally bounded on $`[0,\infty)`$ and $`q(0)>0`$, then $`v(t)=\exp(-\int_0^tq)`$ is the solution of (1) with $`w=q(0)`$, and this $`w`$ does not overshoot.

*Proof.* (a) By (F2), $`q(t)=v(t-1)^b/\int_{t-1}^\infty v^b`$, and $`v(t-1+s)/v(t-1)=\exp(-\int_{t-1}^{t-1+s}q)`$. At $`t=0`$ this reads $`w\int_{-1}^\infty v^b=v(0)=1`$.

(b) Put $`I(t)=\int_{t-1}^\infty v^b`$. That $`q(0)>0`$ says $`I(0)<\infty`$. For $`t\ge0`$, $`q(t)=v(t-1)^b/I(t)=-I'/I`$ almost everywhere. So $`v=I/I(0)`$, $`v'=-v(t-1)^b/I(0)`$ and $`1/I(0)=q(0)=w`$. Also $`v>0`$, as $`q`$ is locally bounded. ∎

**Lemma 4.** For $`b\ge1`$ let $`p_0=\infty`$ on $`[0,\infty)`$ and $`p_n=N_bp_{n-1}`$. Then $`p_n`$ decreases to a function $`p`$ with $`p=N_bp`$. It is non-decreasing on $`[-1,\infty)`$, every $`q`$ of Lemma 3(a) satisfies $`q\le p`$, and $`p`$ belongs to $`w=g(b)`$.

*Proof.* $`p_1\le p_0`$, so by (3) $`p_n`$ decreases in $`n`$.

*$`p_n<\infty`$ on $`[0,n)`$.* Let $`v_n=\exp(-\int_0^tp_n)`$, so $`v_0=1`$ on $`[-1,0]`$ and 0 after. Suppose $`v_{n-1}>0`$ on $`[-1,n-1)`$, and $`v_{n-1}=0`$, $`p_{n-1}=\infty`$ on $`(n-1,\infty)`$ (true for $`n=1`$). Then $`p_n(t)=v_{n-1}(t-1)^b/\int_{t-1}^\infty v_{n-1}^b`$. For $`t<n`$ numerator and denominator are positive and finite, so $`p_n`$ is finite and continuous on $`[0,n)`$. There $`v_n(t)=\int_{t-1}^\infty v_{n-1}^b\big/\int_{-1}^\infty v_{n-1}^b`$, which is positive for $`t<n`$ and tends to 0 as $`t\to n`$. For $`t>n`$, $`p_n=\infty`$ and $`v_n=0`$. This is the induction step.

*Limit.* Fix $`t`$ and $`s`$. For large $`n`$, $`p_n`$ is bounded on $`[t-1,t-1+s]`$. So $`\int p_n\to\int p`$, the exponentials increase to the limit, and monotone convergence gives $`N_bp=p`$.

*Order.* $`q\le p_0`$ gives $`q=N_b^nq\le p_n`$, so $`q\le p`$. By Lemma 1 such a $`q`$ exists. So $`p>0`$ on $`[0,\infty)`$, and $`p\le p_n`$ is locally bounded. By Lemma 3(b), $`p`$ belongs to the gain $`w=p(0)`$, which does not overshoot. By $`q\le p`$ at $`t=0`$ this is the largest such gain, $`g(b)`$. By uniqueness of the solution of (1) with $`w=g(b)`$, $`p=-v'/v`$ for that solution.

*Non-decreasing.* If $`q`$ is non-decreasing on $`[-1,\infty)`$, so is $`N_bq`$: replace $`t`$ by $`t+h`$, and the inner integral grows. $`p_0`$ is non-decreasing, so all $`p_n`$ and $`p`$ are. ∎

**Theorem 3 (property (3.9)).** Let $`1\le b<c`$, and let $`q_b,q_c`$ be the rates $`-v'/v`$ of the threshold solutions, with $`q(0)=w`$ as in Lemma 3. Then $`q_b(t)<q_c(t)`$ for all $`t\ge0`$. So $`g(b)<g(c)`$, and $`u_{b,g(b)}(t)<u_{c,g(c)}(t)`$ for all $`t>0`$. The ratio of the two distances to the target grows with $`t`$.

*Proof.* Let $`p_n`$ be the iterates for $`c`$. We have $`q_b\le p_0`$, and $`q_b\le p_{n-1}`$ gives $`q_b=N_bq_b\le N_cp_{n-1}=p_n`$. So $`q_b\le q_c`$. Then $`q_b(t)=N_bq_b(t)<N_cq_b(t)\le N_cq_c(t)=q_c(t)`$. The sign is strict because $`\int_{t-1}^{t-1+s}q_b>0`$ for $`s>1`$ and the integral for $`q_b`$ is finite. Finally $`g=q(0)`$ and $`v=\exp(-\int_0^tq)`$. ∎

**This proves Conjecture 3.3 completely.** Neither Theorem 4 nor Lemma 5 is needed for it.

*A consequence in the paper.* Its Proposition 5.3, on blow-up of $`z=1/(1-u)`$, assumes Conjecture 3.3. It now holds without that assumption. We compared our reading with the text of arXiv version 2. In its part (iii) we read the comparison $`z(t;w)<z(t;\tilde w)`$ for $`w<\tilde w`$ for as long as the larger solution exists: for $`t<T^*(\tilde w)`$ if $`\tilde w>g`$, and for all $`t>0`$ if $`\tilde w\le g`$.

## 4. What happens at late times: three regimes

Let $`b>1`$. From $`q=wv(t-1)^b/v(t)`$ we get, for $`t>0`$ and $`t\ne1`$,

```math
q'(t)=q(t)\,\big(q(t)-b\,q(t-1)\big).\qquad\text{(4)}
```

**Lemma 5.** If $`w`$ does not overshoot and $`\int^\infty v^{b-1}<\infty`$, then $`w=g(b)`$.

*Proof.* Suppose a larger $`w_2>w_1=w`$ does not overshoot either. Put $`z_i=A_iv_i`$ with $`A_i=w_i^{1/(b-1)}`$. Then $`z_i'=-z_i(t-1)^b`$, $`z_i=A_i`$ on $`[-1,0]`$, $`A_1<A_2`$, and $`z_i`$ decreases to 0. Let $`s_i(x)`$ be the time when $`z_i=x`$, and $`H_i(x)=z_i(s_i(x)-1)`$.

*$`H_1<H_2`$ on $`(0,A_1]`$.* At $`x=A_1`$: $`H_1=A_1<z_2(s_2(A_1)-1)=H_2`$, as $`z_2`$ decreases strictly after 0 and $`s_2(A_1)>0`$. Let $`x_0`$ be the largest level with equality. On $`(x_0,A_1]`$ $`z_2`$ is faster, so it takes less time between two levels. If $`s_1(x_0)\le1`$, then $`H_1(x_0)=A_1`$ and $`s_2(x_0)-s_2(A_1)<s_1(x_0)\le1`$, so $`H_2(x_0)>A_1`$. If $`s_1(x_0)>1`$, let $`y=H_1(x_0)`$; then $`s_2(x_0)-s_2(y)<1`$, so $`H_2(x_0)>y`$. Both contradict equality. So $`D=s_1-s_2`$ strictly increases as $`x`$ decreases.

*Shift.* Take $`t^*\ge1`$ with $`k=b\int_{t^*}^\infty z_1^{b-1}<1`$. Put $`x^*=z_1(t^*)`$, $`h=s_2(x^*)-t^*`$ and $`y(t)=z_1(t)-z_2(t+h)`$. For $`t>t^*`$ the level $`x=z_1(t)<x^*`$ has $`s_2(x)-h=t-D(x)+D(x^*)<t`$, so $`y(t)>0`$. In the same way $`y<0`$ on $`[t^*-1,t^*)`$. So $`y'=z_2(t-1+h)^b-z_1(t-1)^b`$ is positive on $`(t^*,t^*+1)`$ and negative after $`t^*+1`$. (Note $`t+h>0`$ for $`t\ge t^*`$, as $`z_2(t^*+h)=x^*<A_2`$.) Since $`y\to0`$, $`Y:=y(t^*+1)=\max_{t\ge t^*}y>0`$, and

```math
Y=\int_{t^*}^\infty\big(z_1(s)^b-z_2(s+h)^b\big)\,ds\le b\int_{t^*}^\infty z_1^{b-1}y\le kY<Y,
```

a contradiction. ∎

**Lemma 6 (a robust test for "no overshoot").** Let $`b\ge1`$, $`t_0\ge1`$, $`v>0`$ and $`q\le1`$ on $`[t_0-1,t_0]`$, and $`\mathrm e\,w\,v(t_0-1)^{b-1}<1`$. Then $`v>0`$ and $`q\le1`$ for ever. Only the equation after $`t_0-1`$ is used, not the history before it.

*Proof.* For $`t>t_0`$, as long as $`v>0`$, $`q(t)=wv(t-1)^{b-1}\exp(\int_{t-1}^tq)`$ and $`v(t-1)\le v(t_0-1)`$. While $`q\le1`$ on $`[t_0-1,t]`$, $`q(t)\le\mathrm e\,w\,v(t_0-1)^{b-1}<1`$. So $`q`$ cannot leave $`[0,1]`$, and $`v`$ cannot reach 0, where $`q`$ would be infinite. ∎

**Theorem 4.** Let $`b>1`$.

* **(a)** $`w>g`$: overshoot in finite time.
* **(b)** $`w=g`$: $`v`$ is log-concave on $`[-1,\infty)`$, and $`q(t)\ge bq(t-1)`$ for $`t>0`$, so $`q(t)\ge g\,b^{\lfloor t\rfloor}`$. There is a continuous positive function $`P`$ of period 1 with $`-\log v(t)=b^t(P(t)+o(1))`$. The approach is double exponential.
* **(c)** $`w<g`$: $`v(t)\sim((b-1)wt)^{-1/(b-1)}`$. The approach is algebraic, and the leading term has no memory of the delay.

*Proof.* (b) $`q=p`$ is non-decreasing by Lemma 4, so $`v`$ is log-concave. By (4) $`q\ge bq(t-1)`$ (at $`t=1`$ by continuity; for $`t<1`$ it is trivial), and $`q\ge g`$ on $`[0,1)`$. Let $`f=-\log v`$. From $`q=wv(t-1)^b/v`$,

```math
f(t)=b\,f(t-1)+\log\frac{q(t)}w,\qquad t\ge0\quad(f=0\ \text{on}\ [-1,0]).\qquad\text{(5)}
```

Bounds on the last term: $`q\ge w`$. Also $`v(t)\ge w\int_{t-1}^{t-1/2}v^b\ge(w/2)v(t-1/2)^b`$, that is, $`f(t)\le bf(t-1/2)+\log(2/w)`$, so $`f(t)\le Cb^{2t}`$. And $`q(t)\le\int_t^{t+1}q\le f(t+1)`$. So $`0\le\log(q(t)/w)\le C'(1+t)`$. By (5), $`b^{-(t+n)}f(t+n)`$ is non-decreasing in $`n`$ and converges uniformly for $`t\in[0,1]`$, to $`P(t)\ge b^{-t}f(t)`$. $`P`$ is continuous, $`P(0)=P(1)`$, and $`P>0`$ (since $`P(0)=P(1)\ge f(1)/b`$).

(c) If $`q(t)\ge1/2`$ for all large $`t`$, $`v`$ decays exponentially, $`\int v^{b-1}<\infty`$ and $`w=g`$ by Lemma 5. So for $`w<g`$ there are arbitrarily late $`t_0`$ with $`q(t_0)<1/2`$, that is, $`wv(t_0-1)^b<v(t_0)/2`$. Put $`k=wv(t_0)^{b-1}`$. As $`t_0\to\infty`$, $`k\to0`$; take $`k\le1/4`$. Then $`v(t_0+1)\ge v(t_0)-wv(t_0-1)^b\ge v(t_0)/2`$. On $`[t_0+1,t_0+2]`$, $`v\ge v(t_0+1)-wv(t_0)^b\ge v(t_0)(1/2-k)`$ and $`q\le wv(t_0)^b/v\le k/(1/2-k)\le1`$. Also $`\mathrm e\,w\,v(t_0+1)^{b-1}\le\mathrm ek<1`$. Lemma 6 on the window $`[t_0+1,t_0+2]`$ gives $`q\le1`$ for ever, and then $`q\le\mathrm e\,w\,v(t-1)^{b-1}\to0`$. So $`v(t-1)/v(t)=\exp(\int_{t-1}^tq)\to1`$ and $`(v^{1-b})'=(b-1)w(v(t-1)/v(t))^b\to(b-1)w`$. Integrate. ∎

**Corollary 5.** $`g`$ is strictly increasing on $`[1,\infty)`$ and continuous.

*Proof.* The set $`\{(b,w):w>g(b)\}`$ is open (transversal crossing, continuous dependence). So is $`\{b>1,\ w<g(b)\}`$: in (c) finitely many strict inequalities ($`k<1/4`$, $`q(t_0)<1/2`$) hold at $`(b,w)`$. They persist nearby and force $`q\le1`$ for ever, which excludes $`w\ge g`$ by (a) and (b). So $`g`$ is continuous for $`b>1`$. At $`b=1`$: $`g`$ is increasing and upper semicontinuous, hence right-continuous. ∎

**Proposition 5b (computer-assisted).** For $`b=6`$, $`P`$ is not constant: $`P(0.1875)>0.4801`$ and $`P(0.8125)<0.4480`$.

*Proof.* Iterate (5) from $`T=n+s`$:

```math
P(s)=b^{-T}\Big[f(T)+\sum_{j\ge1}b^{-j}\log\frac{q(T+j)}w\Big],
```

with $`q(T+j)\ge b^jq(T)`$ and $`q(T+j)\le f(T+j+1)\le b^{2(j+1)}(f(T)+c/(b-1))`$, $`c=\log(2/w)\ge0`$. The sums are explicit. The values $`f(T)`$ and $`q(T)`$ at $`T=2.1875`$ and $`2.8125`$ are enclosed by ball arithmetic ([check_threshold.py](checks/check_threshold.py)). ∎

## 5. The threshold is b/(b+1) up to a tiny error

Write $`B=b+1`$, $`N=B^2-B+1`$ and $`\varepsilon(b)=b/(b+1)-g(b)`$.

**Theorem 7.** $`\varepsilon(b)>0`$ for all $`b\ge1`$. For $`b\ge2`$

```math
1-\frac1N-3B^{1-B}<\varepsilon(b)\,(b+1)^{b+3}<1.
```

So $`1-g(b)=\frac1{b+1}+(1+O(b^{-2}))(b+1)^{-(b+3)}`$ as $`b\to\infty`$. The upper bound $`\varepsilon<(b+1)^{-(b+3)}`$ also holds on $`[3/2,2]`$, and $`\varepsilon<2.2\,(b+1)^{-(b+3)}`$ on $`[1,3/2]`$ (both computer-assisted).

**Upper bound, $`b\ge2`$ ($`B\ge3`$).** $`\varepsilon>0`$ is Lemma 2. Let $`\eta=B^{-B-2}`$ and $`w^*=b/B-\eta`$. We show that $`w^*`$ satisfies Lemma 6 with strict inequalities. Then $`w^*`$ does not overshoot and $`q\le1`$ for ever, so $`w^*\ne g`$ by Theorem 4(b), and $`w^*<g`$.

With $`x=1-w^*s`$ we have $`v(1+s)=(x^B+B\eta)/B`$ for $`0\le s\le1`$, and $`1-w^*=1/B+\eta`$. So, as long as $`v(2)>0`$, which is clear,

```math
v(2)=\eta+B^{-B-1}(1+B\eta)^B,\qquad v(3)=v(2)-B^{-b}J,\qquad J=\int_{1/B+\eta}^1(x^B+B\eta)^b\,dx.
```

*$`v(3)`$ from below.* For $`x\ge1/B`$ put $`y=B\eta x^{-B}\le1/B`$. As $`b\ge2`$, $`(1+y)^b\le1+by+\frac{b(b-1)}2y^2(1+\frac1B)^{b-2}`$, and $`(1+\frac1B)^{b-2}<\mathrm e`$. So

```math
\begin{aligned}
J&\le\int_0^1x^{Bb}dx+bB\eta\int_0^1x^{Bb-B}dx+\frac{\mathrm e}2b(b-1)B^2\eta^2\int_0^1x^{Bb-2B}dx\\
&=\frac1N+\frac{B\eta}b+\frac{\mathrm e}2\cdot\frac{b(b-1)B^2\eta^2}{B^2-3B+1}\ \le\ \frac1N+\frac{B\eta}b+\mathrm e\,B^2\eta^2,
\end{aligned}
```

since $`Bb-B+1=b^2`$, $`Bb-2B=B^2-3B\ge0`$ and $`b(b-1)=B^2-3B+2\le2(B^2-3B+1)`$. With $`(1+B\eta)^B\ge1+B^2\eta`$ and division by $`\eta`$:

```math
\frac{v(3)}\eta\ge1+B+B^{1-B}-\frac{B^3}N-\frac{B^{2-B}}b-\mathrm eB^{1-2B}=\frac1N-\frac{B^{1-B}}b-\mathrm eB^{1-2B},
```

as $`(B+1)N=B^3+1`$ and $`1-B/b=-1/b`$. Next, $`NB^{1-B}/b`$ and $`N\mathrm eB^{1-2B}`$ decrease for $`B\ge3`$. Their logarithmic derivatives are $`(2B-1)/N-\ln B-(B-1)/B-1/b<0`$ and $`(2B-1)/N-2\ln B-2+1/B<0`$. At $`B=3`$ they are $`7/18`$ and $`7\mathrm e/243`$, with sum $`0.4672<1/2`$. So $`v(3)\ge\eta/(2N)`$.

*One more unit.* $`v(2)=B^{-B-1}\big(\frac1B+(1+B^{-B-1})^B\big)\le1.371\,B^{-B-1}`$. Both terms decrease in $`B`$, the second because, with $`y=B^{-B-1}`$, $`\frac d{dB}[B\ln(1+y)]`$ is at most $`y-By(\ln B+1+1/B)/(1+y)<0`$. At $`B=3`$ the value is $`1.37083`$ to five places. So $`w^*v(2)^b/\eta\le(1-\frac1B)\,1.371^{B-1}B^{-(B^2-B-3)}`$. Times $`N`$ this is $`0.32488`$ at $`B=3`$. It decreases, since its logarithmic derivative is at most

```math
\frac1{B^2-B}+\ln1.371+\frac{2B-1}N-(2B-1)\ln B-\frac{B^2-B-3}B\le0.167+0.316+0.715-5.49-1<0.
```

So $`w^*v(2)^b<\eta/(3N)`$, and on $`[3,4]`$ we have $`v\ge v(3)-w^*v(2)^b>\eta/(6N)>0`$.

*The window $`[4,5]`$.* Dropping the positive terms of the integrand, $`J\ge(1-(1/B+\eta)^N)/N`$, so

```math
\frac{v(3)}\eta\le\frac1N+B\big((1+B\eta)^B-1\big)+\frac{B^3}N\Big(\frac1B+\eta\Big)^N\le\frac17+2B^{1-B}+B^{1-B}\le\frac17+\frac13<1.
```

Here $`(1+B\eta)^B-1\le\exp(B^{-B})-1\le2B^{-B}`$ and $`(1/B+\eta)^N\le B^{-N}\exp(NB^{-B-1})\le1.1\,B^{-N}`$, and $`1.1\,B^{3-N}/N\le B^{1-B}`$ as $`N\ge B+2`$.

So $`w^*v(3)^b<\eta^b\le\eta^2`$, and on $`[4,5]`$ we have $`v\ge v(4)-w^*v(3)^b>\eta(\frac1{6N}-\eta)`$ and $`q\le w^*v(3)^b/v<\eta/(\frac1{6N}-\eta)\le1`$. The last step holds because $`12N\eta\le84/243<1`$ ($`12NB^{-B-2}`$ decreases). And $`\mathrm e\,w^*v(4)^{b-1}\le\mathrm e\,v(3)^{b-1}\le\mathrm e\,\eta<1`$. Lemma 6 with $`t_0=5`$ applies, strictly. ∎

**Lower bound, $`b\ge2`$.** Now $`w=g`$ and $`0<\varepsilon<\eta`$. By (F2) $`v(2)>g\int_1^2v^b`$, that is,

```math
\varepsilon+B^{-B-1}(1+B\varepsilon)^B>B^{-b}\int_{1/B+\varepsilon}^1(x^B+B\varepsilon)^b\,dx\ge\frac{B^{-b}\big(1-(1/B+\varepsilon)^N\big)}N.
```

Divide by $`\eta=B^{-B-2}`$:

```math
\frac\varepsilon\eta>\frac{B^3}N-B-B\big((1+B\varepsilon)^B-1\big)-\frac{B^3}N\Big(\frac1B+\varepsilon\Big)^N\ge\Big(1-\frac1N\Big)-2B^{1-B}-B^{1-B},
```

by $`B^3-BN=B^2-B=N-1`$ and the estimates above. ∎

**The interval $`[1,2]`$ (computer-assisted).** $`g`$ increases. On a cell $`[p,q]`$ of exponents put $`w^*=\frac q{q+1}-c\,(q+1)^{-(q+3)}`$. If $`w^*`$ does not overshoot at exponent $`p`$, then for all $`b`$ in the cell $`g(b)\ge g(p)\ge w^*\ge\frac b{b+1}-c\,(b+1)^{-(b+3)}`$. The program [certify_bound.py](checks/certify_bound.py) checks 400 cells of $`[1,3/2]`$ with $`c=11/5`$ (in the first cell it uses $`g(1)=1/\mathrm e`$) and 500 cells of $`[3/2,2]`$ with $`c=1`$, each by a rigorous enclosure of the solution and Lemma 6. The strict inequality inside a cell follows from the strict monotonicity of $`g`$, and at $`p`$ from the strict inequalities in Lemma 6. The first referee certified the same 900 cells with another method ([env.cpp](audit/env.cpp)), and the second referee did so with a third method. ∎

## 6. General feedback

**Theorem 8.** Let $`F:[0,\infty)\to[0,\infty)`$ be continuous and non-decreasing, $`F(0)=0`$, $`F>0`$ on $`(0,\infty)`$. Let $`v'(t)=-wF(\lvert v(t-1)\rvert)`$, with a continuous non-increasing positive history $`\psi`$, $`\psi(0)=1`$.

* **(a)** There is $`g\in[0,\infty)`$ such that a gain $`w>0`$ overshoots if and only if $`w>g`$. For $`w>g`$ there is one crossing, and $`v_w(t)`$ is strictly decreasing in $`w`$ for each $`t>0`$, also after the overshoot.
* **(b)** If $`F(x)\le Kx`$ on $`(0,\psi(-1)]`$, then $`g>0`$. If $`F(x)/x\to\infty`$ as $`x\to0`$, then $`g=0`$: every $`w>0`$ overshoots. So for powers $`x^b`$ a positive threshold exists exactly for $`b\ge1`$.
* **(c)** Amplitude form: $`z'(t)=-F(\lvert z(t-1)\rvert)`$, $`z=A\psi`$ on $`[-1,0]`$, $`F(x)/x`$ strictly increasing. If $`z_A`$ crosses zero, so does $`z_{A'}`$ for every $`A'>A`$, and $`z_A(t)/A`$ is strictly decreasing in $`A`$ for each $`t>0`$.
* **(d)** Let $`\psi=1`$, and let $`F_1,F_2`$ be $`C^1`$ on $`(0,1]`$ with elasticities $`e_i(x)=xF_i'(x)/F_i(x)>0`$, $`e_1\le e_2`$, $`e_2`$ non-increasing, and $`g_{F_1}>0`$. Then the threshold solutions satisfy $`q_1\le q_2`$, so $`v_1\ge v_2`$ for all $`t`$, and $`g_{F_1}F_1(1)\le g_{F_2}F_2(1)`$.

*Proof.* (a) Theorem 1 with $`G_i=w_iF`$. Openness as in Theorem 2 ($`v'(T)<0`$). Large $`w`$ overshoot: $`v(1)=1-w\int_{-1}^0F(\psi)`$.

(b) Let $`w`$ be so small that $`wF(\psi(-1))\le1/4`$ and $`4wK\le1`$. On $`[0,1]`$, $`v\ge1-wF(\psi(-1))\ge3/4`$ and $`q\le1/3`$. For $`t\ge1`$, while $`q\le1`$ on $`[0,t]`$, $`q(t)\le wKv(t-1)/v(t)\le wK\mathrm e\le\mathrm e/4<1`$. So $`v>0`$ for ever.
Second part: if $`v>0`$ for ever, then $`v\to0`$, and for large $`t`$ $`v(t)\ge\int_t^{t+1}wF(v(s-1))\,ds\ge wF(v(t))`$. So $`F(v)/v\le1/w`$ for arbitrarily small $`v`$, a contradiction.

(c) $`v=z/A`$ solves $`v'=-G_A(\lvert v(t-1)\rvert)`$ with $`G_A(x)=F(Ax)/A=x\,F(Ax)/(Ax)`$, strictly increasing in $`A`$ and non-decreasing in $`x`$. Use Theorem 1.

(d) For a solution that does not overshoot,

```math
q(t)=\frac{F(v(t-1))}{\int_{t-1}^\infty F(v)}=\left(\int_0^\infty\exp\Big(-\int_{t-1}^{t-1+s}e(v(r))\,q(r)\,dr\Big)ds\right)^{-1}=:(N_Fq)(t),\qquad v=\exp\Big(-\int_0^{\,\cdot}q\Big).
```

If $`q\le p`$, with corresponding curves $`v\ge\hat v`$, then $`e_1(v)q\le e_2(v)q\le e_2(\hat v)p`$. So $`N_{F_1}q\le N_{F_2}p`$, and in the same way $`N_{F_2}`$ is monotone. (Where a curve is 0 put $`e_2(0)=\lim_{x\to0}e_2(x)`$, in $`(0,\infty]`$ since $`e_2`$ is positive and non-increasing. So $`e_2p=\infty`$ there, the exponential is 0, and the comparison still holds.) The iterates $`p_n`$ of $`N_{F_2}`$ from $`p_0=\infty`$ (first step computed with $`F_2(v)`$, $`v`$ the indicator function of $`[-1,0]`$) decrease and stay above $`q_1=N_{F_1}q_1`$. Their limit is a fixed point as in Lemma 4: $`v_n`$ increases to $`v`$, and $`e_2(v_n)p_n`$ decreases to $`e_2(v)p`$, locally bounded once $`n`$ is large. It is positive because $`q_1`$ is, and it is the largest one, hence the threshold solution of $`F_2`$. ∎

**Proposition 9 (the monotonicity of the history cannot be dropped).** Let $`b=2`$, $`v(0)=1`$, $`v^2=30`$ on $`[-1,-0.99)`$ and $`v=0`$ on $`[-0.99,0)`$. Then $`w=5/3`$ overshoots, $`w=14/5`$ does not, and $`w=4`$ does.

*Proof.* $`v`$ is piecewise polynomial with rational coefficients. Exact arithmetic ([check_history.py](checks/check_history.py), and again [prop9.py](audit/prop9.py)) gives $`v(3)<0`$ for $`w=5/3`$ and $`v(1)=-1/5`$ for $`w=4`$. For $`w=14/5`$, $`v(2),v(3)>0`$, and with $`D=v(3)-wv(2)^2-wv(3)^2>0`$ one has $`v\ge D`$ and $`q\le wv(3)^2/D\le1`$ on $`[4,5]`$, and $`3wv(3)<1`$, so Lemma 6 applies. ∎

The history jumps, but a small continuous change of it keeps all three strict outcomes. The reason for the effect: the spike lowers $`v`$ quickly to $`m=1-0.3w`$. After that $`v`$ is close to the solution with constant history $`m`$, whose size parameter $`wm^{b-1}`$ is not monotone in $`w`$.

## Credits

* **The conjecture:** Masato Kimura, Hirotaka Kuma, Yikan Liu, Kazunori Matsui, Masahiro Yamamoto and Zhenxing Yang, [arXiv:2508.07268](https://arxiv.org/abs/2508.07268), [doi:10.1007/s40435-026-02011-6](https://doi.org/10.1007/s40435-026-02011-6). They prove (3.7) for $`0<t\le2`$ (Proposition 3.4), and that a solution crosses the target at most once (Theorem 3.2).
* **$`\beta=1`$:** the threshold $`1/\mathrm e`$ is classical; see Győri and Ladas, [*Oscillation Theory of Delay Differential Equations*](https://doi.org/10.1093/oso/9780198535829.001.0001) (1991). We did not open the book.
* **Double-exponential scale:** R. Olach, [*Oscillation and nonoscillation of first order nonlinear delay differential equations*](http://dml.cz/dmlcz/120603) (2004). See also X. H. Tang (2002), not read by us.
* **Lemma 5:** the idea that zeros of a difference are more than one delay apart is in the spirit of [Mallet-Paret and Sell](https://doi.org/10.1006/jdeq.1996.0036) (1996), not opened by us.
* **(3)** is a known fact about stochastic orders in other words: the hazard-rate order is preserved under a likelihood-ratio ordered change of density.

More in [PRIOR_WORK.md](PRIOR_WORK.md).
