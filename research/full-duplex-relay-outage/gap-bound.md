# How large a violation can be, and a test in one variable

> **Added by the referee, checked by two further AI sessions.** The AI referee of this work wrote these results. A second AI session derived every step again, agreed, and rewrote the text. A third, on our other machine, checked the rewritten text. No human has reviewed it, and Lean does not cover it.

The notation is that of [proof.md](proof.md). In particular $`u=1-q`$, $`m=Dq`$, $`z=Bu(s-T)/(1+s)`$ and $`s=Cq/(1+Au^b)`$, with $`C,D,B,T>0`$, $`A\ge0`$ and $`0\le b\le1`$. The outage is $`F`$. Put $`H=B(C-T)/(1+C)`$.

## 1. The relay coefficient is concave

**Lemma.** $`z`$ is a concave function of $`q`$ on $`[0,1)`$.

**Proof.** Since $`(s-T)/(1+s)=(1+T)s/(1+s)-T`$,
```math
\frac zB=(1+T)\frac{us}{1+s}-Tu ,
```
so it is enough that $`us/(1+s)`$ is concave. For $`x,y\ge0`$ write $`x\parallel y=xy/(x+y)`$, with value 0 at $`x=y=0`$. This function is concave and nondecreasing in each argument. If concave functions with values $`\ge0`$ are inserted into it, the result is therefore concave. Now
```math
\frac{us}{1+s}=u\parallel(us).
```
If $`A=0`$ or $`b=0`$, then $`us`$ is a positive multiple of $`u(1-u)`$, which is concave. If $`A>0`$ and $`b>0`$, then
```math
us=C(1-u)\,g(u),\qquad g(u)=\frac{u}{1+Au^b}=u\parallel\frac{u^{1-b}}{A}.
```
Here $`g`$ is concave and nondecreasing, because both $`u`$ and $`u^{1-b}`$ are. The product with $`1-u`$ is concave, since $`((1-u)g)''=(1-u)g''-2g'\le0`$. $`\square`$

## 2. A bound on the rise

**Theorem.** If $`C\le T`$, then $`F`$ never increases. If $`C>T`$, let $`q_*`$ be the unique share with $`s(q_*)=T`$, if there is one. If there is none, $`F`$ never increases. For all $`0<q_L<q_M<q_R\le1`$ and $`q_0=\max(q_L,q_*)`$,
```math
F(q_M)-\max\{F(q_L),F(q_R)\}\le\frac12\left(\frac{T}{Dq_0}\right)^2 .
```

**Proof.** The case $`C\le T`$ is in §4 of proof.md. Let $`C>T`$. The function $`s`$ is continuous and strictly increasing on $`[0,1)`$, and it starts at 0. If it stays at or below $`T`$, which can happen for $`b=0`$, then $`F`$ never increases and there is nothing to prove. Otherwise $`q_*`$ exists. By §4 of proof.md, $`F`$ never increases on $`[0,q_*]`$. So if $`q_M\le q_*`$, the left side is at most 0. Otherwise $`q_0<q_M`$ and $`F(q_0)\le F(q_L)`$, and it is enough to treat $`q_0,q_M,q_R`$. There $`z\ge0`$.

Put $`x=T/m`$ and
```math
a=\max\left(0,\frac{T-zY}{m}\right),\qquad 0\le a\le x .
```
Conditioning on $`Y`$ gives $`F=\mathbb E[1-e^{-a}]`$. Let $`Q=\mathbb E[a]`$. An elementary integral gives
```math
Q=\frac{T}{Dq}\left(1-\psi\left(\frac zT\right)\right),\qquad
\psi(h)=h\left(1-e^{-1/h}\right)\ (h>0),\qquad \psi(0)=0 .
```
With $`v=1/h`$ we have $`\psi'(h)=1-(1+v)e^{-v}\ge0`$ and $`\psi''(h)=-e^{-1/h}/h^3<0`$. So $`\psi`$ is concave and nondecreasing, and by the lemma $`\psi(z(q)/T)`$ is concave in $`q`$ on $`[q_*,1)`$. By continuity this extends to $`q=1`$, where $`z=0`$. For every $`c`$,
```math
Q(q)\le c\iff 1-\psi\left(\frac{z(q)}T\right)-\frac{cDq}{T}\le0 ,
```
and the function on the right is convex. So $`\{Q\le c\}`$ is an interval for every $`c`$, and $`Q`$ is quasiconvex on $`[q_*,1]`$.

From $`a-a^2/2\le1-e^{-a}\le a`$ and $`a\le x`$ we get $`Q-x^2/2\le F\le Q`$. Since $`x`$ decreases in $`q`$,
```math
F(q_M)\le Q(q_M)\le\max\{Q(q_0),Q(q_R)\}\le\max\{F(q_0),F(q_R)\}+\frac{x(q_0)^2}{2}. \qquad\square
```

With all power at the source, outage is $`1-e^{-T/D}`$, which is about $`T/D`$ if this is small. If $`q_0\ge1/2`$, the rise is at most $`2(T/D)^2`$.

**Numerical search, not a proof.** Let $`C\to\infty`$ and fix the outage $`p`$ at $`q=1`$. The largest rises found by the referee's program `audit-opus/extension_more.py` are these.

| $`p`$ | 0.1% | 1% | 5% | 10% | 30% | 50% | 70% | 90% |
|---|---|---|---|---|---|---|---|---|
| Rise | 7.9e-10 | 1.3e-7 | 5.4e-6 | 2.9e-5 | 4.9e-4 | 2.2e-3 | 7.3e-3 | 4.4e-2 |

A separate random search with finite $`C`$, at the levels 1% and 10%, found nothing larger.

## 3. An exact test when the relay is not too strong

For $`s>T`$ let $`\mu(q)`$ be the mean of the probability density on $`[0,T/z]`$ that is proportional to $`e^{-(1-z/m)y}`$. With $`w=T/z`$ and $`d=T/z-T/m`$,
```math
\mu=w\left(\frac1d-\frac1{e^d-1}\right)\quad(d\ne0),\qquad \mu=\frac w2\quad(d=0).
```

**Theorem.** Let $`b>0`$ and $`H<T`$. These three statements are equivalent.

1. $`F`$ is quasiconvex on $`[0,1]`$.
2. $`F`$ never increases on $`[0,1]`$.
3. $`\mu(q)\,\big(z(q)-q\,z'(q)\big)\le T`$ for every $`q<1`$ with $`s(q)>T`$.

**Proof.** *2 and 3 are equivalent.* Where $`s\le T`$, $`F`$ never increases. Where $`s>T`$ and $`q<1`$, the derivative formula in §4 of proof.md writes the derivative of $`1-F`$ as a positive factor times the integral of $`\big(T-(z-qz')y\big)e^{-(1-z/m)y}`$ over $`[0,T/z]`$. That integral is $`\ge0`$ exactly when 3 holds at $`q`$.

*2 implies 1.* This is clear.

*1 implies 2.* We show first that $`q=1`$ is a strict local minimum of $`F`$. If $`C\le T`$, then $`F`$ never increases and there is nothing to prove. Let $`C>T`$. As $`u\to0`$ we have $`s\to C`$, because $`b>0`$, and so $`z=Hu+o(u)`$. The term with $`e^{-T/z}`$ is $`o(u)`$. Hence
```math
\log(1-F)=-\frac{T}{D(1-u)}-\log\left(1-\frac zm\right)+o(u)
=-\frac TD+\frac{H-T}{D}\,u+o(u).
```
Since $`H<T`$, success drops strictly when $`q`$ moves away from 1. A continuous quasiconvex function on $`[0,1]`$ first never increases and then never decreases. The second part would have to end at $`q=1`$, which is impossible at a strict local minimum unless that part is the single point 1. So $`F`$ never increases. $`\square`$

The test does not cover $`H\ge T`$ or $`b=0`$. For $`H>T`$ violations also occur.

The programs `extension_tests.py` and `criterion.py` in `audit-opus/` test the lemma, the bound and the criterion on random parameters.
