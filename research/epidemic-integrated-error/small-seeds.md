# Very small outbreaks: the range of the uniform error bound, and a repair

This note is about Theorem 3 of Prasse and Van Mieghem, [*J. Math. Biol.* 81 (2020), 1299–1355](https://doi.org/10.1007/s00285-020-01542-6), "the 2020 paper". **The theorem stands when the outbreak starts from at least a fixed fraction of the steady state, and it stands for every start when all curing rates are equal.** What follows concerns outbreaks that start from an ever smaller fraction on a network with unequal curing rates.

**Status.**

| Part | Found by | Checked by |
|---|---|---|
| The failure for vanishing seeds (Theorem C in [every-network.md](every-network.md)) | first AI referee | second AI referee, by hand and with separate code |
| Section 2, short argument, and section 4, repair | second AI referee | derived again line by line, and tested with new code, by the AI agent that prepared this page. Then read line by line by one more AI session |
| Section 5, consequences (b) to (e) in this form | the AI agent that prepared this page | one more AI session, by hand, which found no error. Consequences (b) to (d) also agree with what the second referee states |
| Section 5, (f), size of the integral | third AI referee, as a sketch | one more AI session, which completed the proof and tested it with its own code |
| Section 5, (g), limit of the squared error | third AI referee | one more AI session, which wrote out the proof and tested it with its own code |

The third AI referee is the session on our other machine that the [README](README.md) mentions. It also read the rest of this file by hand, before (f) and (g) were added. The session named in the last two rows is a later one, not the one in the rows above.

Nothing in this file is in Lean, and no human has reviewed it.

## 1. What the theorem says and where it holds

We use the notation of [every-network.md](every-network.md): $`A=B-S`$, $`\epsilon=R_0-1`$, $`v_\infty=a\,\omega`$ with $`|\omega|=1`$, $`X=v/a`$, $`w=x_1^\top Ax_1`$. The seed fraction is $`c_0=v_\infty^\top v(0)/|v_\infty|^2`$, and $`\xi(0)=v(0)-c_0v_\infty`$. The approximation (20) is $`q_wv_\infty`$, where $`q_\mu`$ denotes the logistic curve

```math
q_\mu(t)=\frac1{1+\frac{1-c_0}{c_0}e^{-\mu t}} .
```

$`E(t)=|v(t)-v_{\rm apx}(t)|/|v_\infty|`$ is the relative error. We take $`0<c_0<1`$, where (20) is defined.

Theorem 3 assumes Assumptions 1 to 3 and $`|\xi(0)|=O((R_0-1)^p)`$ for some $`p>1`$. It concludes that $`E(t)\le\sigma(R_0-1)^{s-1}`$ for all $`t\ge0`$, with $`s=\min\{p,2\}`$ and a constant $`\sigma`$, as $`R_0\downarrow1`$. For an initial state that is small or parallel to the steady state this becomes $`E(t)\le\sigma(R_0-1)`$, equation (22).

The statement has no lower limit on $`c_0`$. A seed $`v(0)=c_0v_\infty`$ has $`\xi(0)=0`$ and meets every hypothesis, however small $`c_0`$ is. Such seeds are in the paper's own range. If $`|v(0)|=O((R_0-1)^p)`$ with $`p>1`$, then $`c_0=O((R_0-1)^{p-1})\to0`$, since $`|v_\infty|`$ has order $`R_0-1`$. The constant $`\sigma`$ may depend on the family of networks and seeds, but not on $`R_0`$. That is enough for the argument below, which follows one family.

The bound holds

* when $`c_0\ge c_*>0`$ along the limit, for example for a fixed ratio $`v(0)=r_0v_\infty`$ as in Corollary 1 of the paper, or the 1% seeds of its simulations;
* when all curing rates are equal, for every seed, so Corollary 3 for the homogeneous model is not affected;
* with an extra factor $`1+\log(1/c_0)`$, for every seed;
* without any condition on the seed fraction if $`w`$ is replaced by the largest eigenvalue of $`B-S`$.

These four statements are proved in sections 4 and 5.

## 2. A short argument for unequal curing rates

It uses none of Theorems A to D.

**Fix one network** with $`R_0>1`$ and curing rates that are not all equal. Let $`v(0)=c_0v_\infty`$, so $`\xi(0)=0`$. We show $`\sup_tE\to1`$ as $`c_0\to0`$.

**The two growth rates.** Let $`\lambda`$ be the largest eigenvalue of the symmetric matrix $`A=B-S`$, with unit eigenvector $`y_1>0`$. As $`w=x_1^\top Ax_1`$ and $`|x_1|=1`$, we have $`\lambda\ge w>0`$. Equality holds only if $`x_1`$ is an eigenvector of $`A`$. As $`Ax_1=(R_0-1)Sx_1`$ and all entries of $`x_1`$ are positive, this happens only if all curing rates are equal. So here $`\lambda>w`$.

**The exact solution is close to the steady state at a time near $`\log(1/c_0)/\lambda`$.** On $`[0,1]^N`$ the off-diagonal derivatives $`(1-v_i)\beta_{ij}`$ of the right-hand side are nonnegative. So a function that starts below $`v`$ and satisfies the differential *inequality* $`z'\le Az-z\circ Bz`$ stays below $`v`$.

* First take $`z=\sigma(t)y_1`$, where $`\sigma'=\lambda\sigma-C\sigma^2`$ with $`C=\max_i(By_1)_i`$, and $`\sigma(0)=c_0m_0`$ with $`m_0=\min_iv_{\infty,i}/y_{1,i}`$. The right-hand side at $`z`$ is $`\lambda\sigma y_1-\sigma^2y_1\circ By_1\ge\sigma'y_1`$. Its entries stay in $`[0,1]`$, because $`\sigma`$ never exceeds the larger of $`\sigma(0)`$ and $`\lambda/C`$, and $`(By_1)_i=(\lambda+\delta_i)y_{1,i}`$. At $`t_1=\log(1/c_0)/\lambda`$ the solution of the scalar equation is at least $`\lambda m_0/(\lambda+Cm_0)`$. So $`v(t_1)\ge s_0v_\infty`$ with $`s_0=\frac{\lambda m_0}{\lambda+Cm_0}\min_i\frac{y_{1,i}}{v_{\infty,i}}>0`$, which does not depend on $`c_0`$.
* From then on take $`z=s(t)v_\infty`$ with $`s'=ms(1-s)`$, $`m=\min_i(Bv_\infty)_i>0`$ and $`s=s_0`$ at $`t_1`$. Since $`Av_\infty=v_\infty\circ Bv_\infty`$, the right-hand side at $`z`$ is $`s(1-s)\,v_\infty\circ Bv_\infty\ge s'v_\infty`$. So for every $`\eta>0`$ there is a time $`T`$, not depending on $`c_0`$, with $`v(t_1+T)\ge(1-\eta)v_\infty`$.

**The approximation is still near zero then.** The log-odds of $`q_w`$ at $`t_1+T`$ are

```math
wt_1-\log\frac{1-c_0}{c_0}+wT=-\left(1-\frac w\lambda\right)\log\frac1{c_0}+O(1)\longrightarrow-\infty .
```

Hence $`E(t_1+T)\ge1-\eta-q_w(t_1+T)\to1-\eta`$. As $`v`$ and $`v_{\rm apx}`$ both lie between 0 and $`v_\infty`$, $`E\le1`$ always. So $`\sup_tE\to1`$. ∎

**Consequence for (21) and (22).** Take any sequence of networks with $`R_0\to1`$ that meets the assumptions and has unequal curing rates. For each network choose $`c_0`$ so small that $`\sup_tE\ge1/2`$. All hypotheses of Theorem 3 hold, with $`\xi(0)=0`$, and no bound $`\sigma(R_0-1)^{s-1}`$ holds. ∎

**Consequence for the integral.** By the same argument, $`E\ge1-2\eta`$ from $`t_1+T`$ until the time when $`q_w=\eta`$, which is $`\log(1/c_0)/w-O(1)`$. So $`I=\int_0^\infty E\,dt`$ is at least $`(1-2\eta)(1/w-1/\lambda)\log(1/c_0)-O(1)`$. On any network with unequal curing rates it can be made as large as one likes. This also holds along a sequence whose curing rates become equal only in the limit, as stated after Theorem B in [every-network.md](every-network.md). ∎

These seeds are extremely small. For seeds that shrink like a power of $`R_0-1`$ the effect is only a logarithm, see 5(c) and the numbers in section 6.

## 3. The step in the published proof

The step is in Appendix E of the 2020 paper, from Lemma 10 to Lemma 11. Lemma 10 bounds the perturbation of the logistic equation by a constant $`\kappa=O((R_0-1)^s)`$ that does not become smaller when the solution is small. When $`c_0(1-c_0)<\kappa/(4w)`$, that is, for $`c_0`$ below a constant times $`(R_0-1)^{s-1}`$, the lower comparison function is not defined, because the argument of its artanh is below $`-1`$. Lemma 11 then takes a constant from the bound (104) at fixed parameters. That bound contains $`e^{-2\Upsilon(0)}=(1-c_0)/c_0`$ and is not uniform as $`c_0\to0`$.

The cause is real and not only a matter of proof. The exact solution first grows at the rate $`\lambda`$, which exceeds $`w`$ by $`(R_0-1)^2(f^\top Gf+o(1))`$. A very small outbreak takes long enough for this difference to add up.

## 4. The repair: replace $`w`$ by the largest eigenvalue of $`B-S`$

**Theorem R.** Under Assumptions 1 to 3 there is a constant $`C`$, depending only on the sequence of networks, such that far enough along the sequence, for every admissible seed with $`0<c_0<1`$ and all $`t\ge0`$,

```math
\frac{|v(t)-q_\lambda(t)v_\infty|}{|v_\infty|}\ \le\ \frac{|\xi(0)|}{|v_\infty|}+C(R_0-1).
```

So formula (20), with $`w`$ replaced by $`\lambda`$ and the same phase $`\Upsilon(0)`$, has the rate of (22) for every seed parallel to $`v_\infty`$, with no lower limit on its size. In the setting of Theorem 3, where $`|\xi(0)|=O((R_0-1)^p)`$ with $`p>1`$, the right-hand side is $`O((R_0-1)^{s-1})`$, as in (21), since $`|v_\infty|`$ has order $`R_0-1`$.

*Proof.* As in [every-network.md](every-network.md), Step 0, $`a=O(\epsilon)`$, $`\omega\to x`$ and $`A\to-M`$, where $`M`$ is positive semidefinite with simple kernel spanned by $`x>0`$. So $`\lambda\to0`$ and $`y_1\to x`$, and for a constant $`\gamma>0`$ the other eigenvalues of $`A`$ are at most $`-2\gamma`$. Also $`w\ge\epsilon\min_i\delta_i`$ and $`\lambda\ge w`$, so $`a/\lambda`$ is bounded. Pairing $`A\omega=a\,\omega\circ B\omega`$ with $`y_1`$ gives $`\lambda\,y_1^\top\omega=a\,y_1^\top(\omega\circ B\omega)`$, so $`\lambda/a`$ is bounded too.

*Splitting.* $`X=v/a`$ satisfies $`X'=AX-a\,X\circ BX`$ and $`0\le X\le\omega`$. Write $`X=y\,y_1+r`$ with $`r\perp y_1`$. Since $`X\ge0`$ and the entries of $`y_1`$ are bounded below, $`|X|\le Cy`$. Pairing with $`y_1`$ gives $`|y'|\le(\lambda+Ca)y\le Cay`$, so $`y(\tau)\le e^{Ca|t-\tau|}y(t)`$.

*The transverse part.* As $`y_1`$ is an eigenvector of $`A`$, projecting off $`y_1`$ gives $`|r|'\le-2\gamma|r|+Ca\,y^2`$. Hence

```math
|r(t)|\le e^{-2\gamma t}|r(0)|+Ca\,y(t)^2 .
```

Since $`|r(0)|\le Cy(0)\le Ce^{Cat}y(t)`$, also $`|r(t)|\le Cy(t)(e^{-\gamma t}+a\,y(t))`$.

*A linear equation for $`1/y`$.* Let $`\theta'=y_1^\top(y_1\circ By_1)`$, which is bounded above and below. Then $`y_1^\top(X\circ BX)=y^2(\theta'+\varrho)`$ with $`|\varrho|\le C(e^{-\gamma t}+a)`$. So $`u=1/y`$ satisfies $`u'=-\lambda u+a(\theta'+\varrho)`$, and

```math
u(t)=e^{-\lambda t}u(0)+\frac{a\theta'}\lambda(1-e^{-\lambda t})+O(a),
```

because $`a\int_0^t(e^{-\gamma\tau}+a)e^{-\lambda(t-\tau)}d\tau\le Ca+Ca^2/\lambda=O(a)`$.

*The two constants.* Apply the splitting to the steady state $`X=\omega`$. It is constant in time, so the bound on $`r`$ gives $`|r_\infty|\le Ca`$ as $`t\to\infty`$. Then $`y_\infty=\sqrt{1-|r_\infty|^2}=1+O(a^2)`$ and $`|y_1-\omega|=O(a)`$. The equation for $`y`$ gives $`0=\lambda y_\infty-a\,y_\infty^2(\theta'+O(a))`$, so $`a\theta'/\lambda=1+O(a)`$. Next, $`c_0=\omega^\top X(0)`$ and $`y(0)=y_1^\top X(0)`$, so $`|y(0)-c_0|\le|y_1-\omega|\,|X(0)|\le Ca\,y(0)`$ and $`u(0)=(1+O(a))/c_0`$.

*Comparison.* We have $`1/q_\lambda=e^{-\lambda t}/c_0+1-e^{-\lambda t}\ge1`$. Both terms are nonnegative, so $`u=(1+O(a))/q_\lambda`$, uniformly in $`t`$ and in the seed. Hence $`|y-q_\lambda|=O(a)`$. Finally

```math
X-q_\lambda\omega=r+(y-q_\lambda)y_1+q_\lambda(y_1-\omega),
```

so $`|X-q_\lambda\omega|\le|r(0)|+Ca`$. And $`r(0)=X(0)-y(0)y_1`$ differs from $`X(0)-c_0\omega=\xi(0)/a`$ by $`O(a)`$. ∎

## 5. Consequences for the original formula

**(a) The gap between the rates.** $`\lambda-w=\epsilon^2(f^\top Gf+o(1))`$, with $`f`$ and $`G`$ as in [every-network.md](every-network.md). To see this, scale the eigenvector as $`x_1+e`$ with $`e\perp x_1`$. Projecting $`(A-\lambda)(x_1+e)=0`$ off $`x_1`$ and using $`Ax_1=\epsilon Sx_1`$ gives $`e/\epsilon\to Gf`$. Pairing with $`x_1`$ gives $`\lambda=w+\epsilon(Sx_1)^\top e`$.

**(b) Equal curing rates.** Then $`\lambda=w`$ by section 2, and Theorem R is the bound for the original formula. So Theorem 3 holds for every seed when the curing rates are equal along the whole sequence.

**(c) One logarithm is enough.** For every admissible seed with $`0<c_0<1`$, far enough along the sequence,

```math
\sup_tE\ \le\ \frac{|\xi(0)|}{|v_\infty|}+C(R_0-1)\left(1+\log\frac1{c_0}\right).
```

*Proof.* Put $`L=\log\frac{1-c_0}{c_0}`$ and $`\varsigma(y)=1/(1+e^{-y})`$, so $`q_\mu=\varsigma(\mu t-L)`$. Then $`\partial q_\mu/\partial\mu=t\,\varsigma'(\mu t-L)\le t\,e^{-|\mu t-L|}\le(1+\max(L,0))/\mu`$. So $`|q_\lambda-q_w|\le\frac{\lambda-w}w(1+\log(1/c_0))`$. Use (a) and Theorem R. ∎

In particular (21) and (22) hold if $`c_0\ge c_*>0`$. If $`1<p<2`$ and $`c_0`$ is at least a fixed power of $`R_0-1`$, (21) holds as printed, because $`(R_0-1)\log(1/c_0)`$ is then smaller than $`(R_0-1)^{p-1}`$.

**(d) The logarithm is needed, and the exact size.** For seeds with $`c_0\le1/2`$, far enough along the sequence,

```math
\left|\ \sup_tE-\tanh\left(\frac{\lambda-w}{2(\lambda+w)}\log\frac{1-c_0}{c_0}\right)\right|\ \le\ \frac{|\xi(0)|}{|v_\infty|}+C(R_0-1).
```

By (a), the argument of the tanh is $`\frac14(sK_f+o(1))(R_0-1)\log\frac{1-c_0}{c_0}`$, with $`s`$ and $`K_f`$ as in [every-network.md](every-network.md), and $`K_f>0`$ when the limiting curing rates are unequal.

*Proof.* By Theorem R it is enough to show the bound for $`\sup_t(q_\lambda-q_w)`$ in place of $`\sup_tE`$. Put $`b=\frac{\lambda-w}{\lambda+w}=O(\epsilon)`$, $`L\ge0`$ as above, $`m=\frac{\lambda+w}2t-L`$ and $`d=\frac{\lambda-w}2t=b(m+L)`$. The log-odds of $`q_\lambda`$ and $`q_w`$ are $`m+d`$ and $`m-d`$, so the difference is

```math
\phi(m,d)=\varsigma(m+d)-\varsigma(m-d)=\frac{\sinh d}{\cosh m+\cosh d}\le\tanh\frac d2 .
```

*Lower bound.* At $`m=0`$ we have $`d=bL=:d_0`$ and equality, so the supremum is at least $`\tanh(d_0/2)`$.

*Upper bound.* If $`m\le0`$, then $`d\le d_0`$ and $`\phi\le\tanh(d_0/2)`$. If $`0<m\le4(d_0+1)`$, then by concavity $`\phi\le\tanh\frac{d_0}2+\frac{bm}2\mathrm{sech}^2\frac{d_0}2\le\tanh\frac{d_0}2+2bm\,e^{-d_0}\le\tanh\frac{d_0}2+8b`$. If $`m>4(d_0+1)`$ and $`b\le1/4`$, then $`d\le m/2`$. There $`\partial\phi/\partial d\le2e^{-(m-d)}\le2e^{-m/2}`$, so $`\phi(m,d)\le\phi(m,d_0)+2bm\,e^{-m/2}\le\tanh\frac{d_0}2+2b`$. ∎

**(e) The dividing line.** Let the limiting curing rates be unequal and let $`v(0)=c_0v_\infty`$ with $`c_0\le1/2`$. By (d), $`\sup_tE=O(R_0-1)`$ if and only if $`c_0`$ is bounded below, and $`\sup_tE\to0`$ if and only if $`(R_0-1)\log(1/c_0)\to0`$.

**(f) The size of the integral.** *Sketched by one AI referee, completed and checked by one more AI session; no human review.* There is a constant $`C`$, depending only on the sequence of networks, such that far enough along the sequence, for every admissible seed with $`0<c_0<1`$,

```math
\left|\ I-\left(\frac1w-\frac1\lambda\right)\log\frac1{c_0}\ \right|\ \le\ C .
```

The main term is the integral of the difference between the two logistic curves. For unequal limiting curing rates $`1/w-1/\lambda\to K_f>0`$. For equal curing rates $`w=\lambda`$ and the main term is zero.

*Proof.* We use the notation of section 4 and of [every-network.md](every-network.md). In particular $`X=c\,\omega+\zeta`$, $`X=y\,y_1+r`$ and $`a=O(R_0-1)`$, and both $`a/\lambda`$ and $`\lambda/a`$ are bounded. We write $`\varsigma(m)=1/(1+e^{-m})`$ and $`C`$ for constants that may change from line to line.

*Reduction.* From $`1-q_\mu=\frac{(1-c_0)e^{-\mu t}}{c_0+(1-c_0)e^{-\mu t}}`$ we get $`\int_0^\infty(1-q_\mu)\,dt=\frac1\mu\log\frac1{c_0}`$. As $`\lambda\ge w`$, $`q_\lambda\ge q_w`$, and so $`\int(q_\lambda-q_w)\,dt`$ is exactly the main term. Since $`E=|X-q_w\omega|`$ and $`|\omega|=1`$,

```math
\big|E-(q_\lambda-q_w)\big|\le|X-q_\lambda\omega|\le|\zeta|+|c-q_\lambda| .
```

By (7) and (10) of [every-network.md](every-network.md), $`\int|\zeta|\,dt\le C`$. It remains to show

```math
\int_0^\infty|c-q_\lambda|\,dt\le C.\qquad\text{(1)}
```

*Step 1. The shape.* Let $`\hat y=y/y_\infty`$. Then $`0<\hat y<1`$, because $`0\le X\le\omega`$, $`X\ne0,\omega`$ and $`y_1>0`$. Let $`z=r/y`$, $`z_\infty=r_\infty/y_\infty`$ and $`\Delta=z-z_\infty`$. We claim

```math
|\Delta|\le C(1-\hat y)\qquad\text{at all times.}\qquad\text{(2)}
```

As $`\omega-X\ge0`$ and the entries of $`y_1`$ are bounded below, $`|\omega-X|\le C\,y_1^\top(\omega-X)\le C(1-\hat y)`$. If $`\hat y\ge1/2`$, then (2) follows from $`\Delta=(r-r_\infty)/y+r_\infty(1/y-1/y_\infty)`$. If $`\hat y<1/2`$, then $`|z|\le|X|/y\le C`$, so $`|\Delta|\le C\le2C(1-\hat y)`$.

*Step 2. The log-odds of $`\hat y`$.* Put

```math
\mathcal N(z)=(y_1+z)\circ B(y_1+z),\qquad n(z)=y_1^\top\mathcal N(z),\qquad \Phi(z)=\mathcal N(z)-n(z)\,(y_1+z).
```

Note that $`\Phi(z)\perp y_1`$. Then $`X\circ BX=y^2\mathcal N(z)`$, and the equation for $`X`$ becomes

```math
y'=\lambda y-a\,y^2n(z),\qquad z'=(A-\lambda)z-a\,y\,\Phi(z).
```

The steady state gives $`\lambda=a\,y_\infty n(z_\infty)`$ and $`(A-\lambda)z_\infty=a\,y_\infty\Phi(z_\infty)`$. As $`z`$ stays bounded, $`n`$ and $`\Phi`$ are Lipschitz where we need them. For $`\hat\Lambda=\log\frac{\hat y}{1-\hat y}`$ the first equation gives

```math
\hat\Lambda'=\lambda-a\,y_\infty\,\big(n(z)-n(z_\infty)\big)\,\frac{\hat y}{1-\hat y}.\qquad\text{(3)}
```

By (2), $`|\hat\Lambda'|\le Ca`$. Since $`(\log(1-\hat y))'=-\hat y\,\hat\Lambda'`$, we get $`1-\hat y(\tau)\le e^{Ca|t-\tau|}(1-\hat y(t))`$ for all $`t,\tau\ge0`$.

*Step 3. The shape settles.* Subtract the two equations for $`z`$ and $`z_\infty`$:

```math
\Delta'=(A-\lambda)\Delta-a\,y\,\big(\Phi(z)-\Phi(z_\infty)\big)+a\,y_\infty(1-\hat y)\,\Phi(z_\infty).
```

On $`y_1^\perp`$ the matrix $`A-\lambda`$ is at most $`-2\gamma`$. So $`|\Delta|'\le-\gamma|\Delta|+Ca(1-\hat y)`$ for small $`a`$. Start from (2) at time 0, and use step 2 to compare $`1-\hat y`$ at different times:

```math
|\Delta(t)|\le C\,(1-\hat y(t))\,(e^{-\gamma t/2}+a).
```

*Step 4. Integrate.* Put this in (3). Then $`|\hat\Lambda'-\lambda|\le Ca\,\hat y\,(e^{-\gamma t/2}+a)`$, so

```math
\left|\hat\Lambda(t)-\hat\Lambda(0)-\lambda t\right|\le Ca+Ca^2\int_0^t\hat y\,d\tau .
```

*Step 5. From $`\hat y`$ back to $`c`$.* Both $`X`$ and $`\omega-X`$ have nonnegative entries, the entries of $`\omega`$ are bounded below, $`|y_1-\omega|=O(a)`$ and $`y_\infty=1+O(a^2)`$. Hence

```math
\frac{\hat y}c=\frac{y_1^\top X}{y_\infty\,\omega^\top X}=1+O(a),\qquad
\frac{1-\hat y}{1-c}=\frac{y_1^\top(\omega-X)}{y_\infty\,\omega^\top(\omega-X)}=1+O(a)
```

at every time. So $`\hat\Lambda`$ and $`\Lambda=\log\frac c{1-c}`$ differ by $`O(a)`$, also at time 0.

*Step 6. The time integral of $`\hat y`$.* Let $`L=\log\frac{1-c_0}{c_0}=-\Lambda(0)`$, $`m=\lambda t-L`$ and $`m_+=\max(m,0)`$. By the proof of Theorem R, $`\hat y\le Cq_\lambda`$. Moreover

```math
\int_0^tq_\lambda\,d\tau=\frac1\lambda\log\big(1+c_0(e^{\lambda t}-1)\big)\le\frac1\lambda\log(1+e^m)\le\frac1\lambda(1+m_+).\qquad\text{(4)}
```

Steps 4 and 5 now give, for all $`t\ge0`$ and all seeds,

```math
|\Lambda(t)-m|\le Ca(1+m_+).\qquad\text{(5)}
```

*Step 7. The end.* The log-odds of $`c`$ and $`q_\lambda`$ are $`\Lambda`$ and $`m`$. For small $`a`$ the right-hand side of (5) is at most $`1+|m|/2`$. So every number between $`m`$ and $`\Lambda`$ has absolute value at least $`|m|/2-1`$. With $`\varsigma'(x)\le e^{-|x|}`$ the mean value theorem gives

```math
|c-q_\lambda|\le Ca(1+|m|)e^{-|m|/2}.\qquad\text{(6)}
```

As $`dt=dm/\lambda`$ and $`a/\lambda`$ is bounded, (1) follows. ∎

The programs [size_of_integral.py](second-reading/size_of_integral.py) and [log_odds.py](second-reading/log_odds.py) test the statement and estimate (5) in floating point, on five networks.

**(g) The squared error for smaller seeds.** *Written by one AI referee and checked by one more AI session; no human review.* If $`(R_0-1)\log^2(1/c_0)\to k`$ with $`0<k<\infty`$, then for all admissible seeds, on every network,

```math
\int_0^\infty E^2\,dt\ \longrightarrow\ \frac{s\,K_f^2}6\,k ,
```

with $`s`$ and $`K_f`$ as in [every-network.md](every-network.md). The limit is positive exactly when the limiting curing rates are unequal.

*Proof.* Let $`\epsilon=R_0-1`$ and $`\ell=\log(1/c_0)`$. As $`\epsilon\ell^2\to k>0`$, we have $`\ell\to\infty`$, $`c_0\to0`$ and $`\epsilon\ell\to0`$. Also $`L=\log\frac{1-c_0}{c_0}=\ell+o(1)`$.

*Step 1. $`E`$ may be replaced by $`q_\lambda-q_w`$, at all times together.* As in (f), $`|E-(q_\lambda-q_w)|\le|X-q_\lambda\omega|`$. So by the triangle inequality in $`L^2(0,\infty)`$ the square roots of $`\int E^2`$ and $`\int(q_\lambda-q_w)^2`$ differ by at most the square root of

```math
\int_0^\infty|X-q_\lambda\omega|^2dt\ \le\ \sup_t|X-q_\lambda\omega|\cdot\int_0^\infty|X-q_\lambda\omega|\,dt .
```

The integral on the right is bounded by the proof of (f). The supremum is at most $`|\zeta(0)|+Ca`$ by Theorem R, and $`|\zeta(0)|\le Cc_0`$ by (5) of [every-network.md](every-network.md). So the product tends to 0.

*Step 2. The two logistic curves.* Put $`\nu=(\lambda-w)/\lambda`$ and $`m=\lambda t-L`$. By (a) and $`\lambda/\epsilon\to s`$, $`\nu=\epsilon(sK_f+o(1))`$. So $`\nu L\to0`$. The log-odds of $`q_\lambda`$ and $`q_w`$ are $`m`$ and $`wt-L=m-\nu(m+L)`$. By the mean value theorem

```math
q_\lambda-q_w=\nu\,(m+L)\,\varsigma'(m^*),\qquad m-\nu(m+L)\le m^*\le m .
```

Suppose first that $`K_f>0`$. For fixed $`m`$ this difference divided by $`\nu L`$ tends to $`\varsigma'(m)`$. For $`\nu\le1/2`$, $`\nu L\le1`$ and $`L\ge1`$ we have $`|m^*|\ge|m|/2-1`$. So the quotient is at most $`C(1+|m|)e^{-|m|/2}`$ for all $`m\ge-L`$. This bound has an integrable square, so by dominated convergence, with $`dt=dm/\lambda`$,

```math
\int_0^\infty(q_\lambda-q_w)^2dt=\frac{\nu^2L^2}\lambda\left(\int_{-\infty}^\infty\varsigma'(m)^2dm+o(1)\right),\qquad
\int_{-\infty}^\infty\varsigma'(m)^2dm=\int_0^1q(1-q)\,dq=\frac16 .
```

Finally $`\nu^2L^2/\lambda=(s^2K_f^2+o(1))\,\epsilon^2\ell^2/(\epsilon s)\to s\,K_f^2\,k`$.

If $`K_f=0`$, then $`\nu=o(\epsilon)`$. The same bound shows that the integral is at most $`C\nu^2L^2/\lambda\to0`$. ∎

The bound in step 2 also shows where the integral comes from. The times with $`|m|>M`$ contribute at most $`C\int_{|m|>M}(1+|m|)^2e^{-|m|}dm+o(1)`$, which is small for large $`M`$. So only the window in which the epidemic takes off matters.

**The whole range for unequal limiting curing rates and $`c_0\to0`$.** Put $`k=\lim(R_0-1)\log^2(1/c_0)`$. If $`k=0`$ the integral of $`E^2`$ tends to 0, by Theorem D. If $`0<k<\infty`$ it tends to $`sK_f^2k/6`$. If $`k=\infty`$ it tends to infinity: by the proof of Theorem C, $`E`$ is at least a constant times $`\min\{1,(R_0-1)\log(1/c_0)\}`$ on a time window of length $`2/w`$.

**Numbers** from [second-reading/squared_error.py](second-reading/squared_error.py). Path on three nodes, curing rates 1, 1.7, 0.6, parallel seeds with $`(R_0-1)\log^2(1/c_0)=1`$:

| $`R_0-1`$ | 0.01 | 0.001 | 0.0001 | 0.00001 | limit |
|---|---|---|---|---|---|
| integral of $`E^2`$ | 0.002565 | 0.002953 | 0.003083 | 0.003125 | 0.003145 |

## 6. Numbers

From [checks/small_seeds.py](checks/small_seeds.py), written for this page and independent of the referees' programs. Full output is in [checks/small_seeds.log](checks/small_seeds.log).

**One fixed network, smaller and smaller seeds.** Path on three nodes, curing rates 1, 1.7, 0.6, $`v(0)=c_0v_\infty`$. Largest relative error over all times:

| $`R_0`$ | Formula | $`c_0=e^{-10}`$ | $`e^{-50}`$ | $`e^{-200}`$ | $`e^{-600}`$ |
|---|---|---|---|---|---|
| 1.5 | original, rate $`w`$ | 0.104 | 0.495 | 0.975 | 1.000 |
| 1.5 | repaired, rate $`\lambda`$ | 0.020 | 0.020 | 0.020 | 0.020 |
| 1.1 | original, rate $`w`$ | 0.029 | 0.151 | 0.548 | 0.952 |
| 1.1 | repaired, rate $`\lambda`$ | 0.005 | 0.005 | 0.005 | 0.005 |

With equal curing rates both formulas are the same and the error does not depend on $`c_0`$.

**Approaching the threshold.** The same network, largest relative error divided by $`R_0-1`$:

| $`R_0-1`$ | Formula | $`c_0=0.3`$ | $`c_0=R_0-1`$ | $`(R_0-1)^2`$ | $`(R_0-1)^6`$ |
|---|---|---|---|---|---|
| 0.1 | original | 0.045 | 0.065 | 0.126 | 0.405 |
| 0.01 | original | 0.048 | 0.137 | 0.289 | 0.911 |
| 0.001 | original | 0.048 | 0.214 | 0.448 | 1.393 |
| 0.1 | repaired | 0.045 | 0.050 | 0.052 | 0.052 |
| 0.01 | repaired | 0.048 | 0.055 | 0.056 | 0.056 |
| 0.001 | repaired | 0.048 | 0.056 | 0.056 | 0.056 |

In the second column the original formula is within its proved range and the ratio settles. In the columns to its right the ratio keeps growing, slowly. For these seeds the error itself is still small, at most 0.041. The program does the same for three other networks and for seeds on one node and random seeds.

**The tanh law.** At $`R_0-1=0.01`$ with $`c_0=e^{-600}`$ the largest error is 0.2005 on this network, and 5(d) without its error term gives 0.2009.

**Referee's numbers.** The second referee used another path with these curing rates and 113-bit arithmetic. For $`c_0=e^{-1/(R_0-1)^2}`$ at $`R_0-1=0.05`$, $`0.02`$, $`0.01`$ the largest error was 0.530, 0.912, 0.996.

## 7. Where the bound is repeated

The bound also appears in Theorem 3.7 of [Prasse's thesis (2021)](https://repository.tudelft.nl/file/File_e11675d9-4ede-454c-8eac-832d0d0a516a) and, as an absolute error of order $`(R_0-1)^2`$ for initial states of norm at most of that order, in the text on Fig. 3 of Prasse, Devriendt and Van Mieghem, [*Chaos* 31 (2021), 063115](https://doi.org/10.1063/5.0048779). Seeds of norm $`(R_0-1)^2`$ have a fraction $`c_0`$ of order $`R_0-1`$. For seeds of that norm parallel to $`v_\infty`$ and unequal limiting curing rates, 5(d) shows that the bound is missed by a logarithm. The same remarks on range apply.

Theorem 4 of the 2020 paper compares the model with a homogeneous one that grows at the rate $`w`$, and Corollary 2 builds on Theorem 3. We have proved nothing about them. The second referee saw the same effect for Theorem 4 in numbers. On a path with unequal curing rates at $`R_0-1=10^{-4}`$ the error divided by $`R_0-1`$ is 0.091, 0.265, 0.548 and 1.707 for parallel seeds with $`c_0=0.3`$, $`R_0-1`$, $`(R_0-1)^2`$ and $`(R_0-1)^6`$. With equal curing rates it stays at 0.140.
