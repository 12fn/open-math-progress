# Proof: the melded interval for paired yes/no data always covers

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Claude) wrote this proof and a fresh AI referee (Claude) read every step. The referee's six corrections are applied. The AI agent that built this page then set the formulas in mathematical type, reworded a few sentences and moved the last section to its own file. A second AI referee (also Claude), on another machine, then read this version step by step and found no wrong step.

This proves Proposition 1 (Validity) of Fay and Lumbard ([doi:10.1002/sim.8829](https://doi.org/10.1002/sim.8829)), which they state as "not yet proven", for every number of pairs $`n`$ and every level.

**What is ours and what is not.** The link is ours, as far as we found: the p-value behind the melded interval is Gaffke's p-value for the mean of the pair signs, or is bounded below by it (section 2). That Gaffke's p-value is valid was conjectured by Gaffke (2005) and proved by Nikos Vlassis and Philip Thomas ([arXiv:2607.08415](https://arxiv.org/abs/2607.08415), July 2026). Sections 3 and 4 write out their argument for our special case, so that this file can be checked without another paper. **The method there is theirs.**

## 1. Setting and exact statements

Pairs $`i=1,\ldots,n`$ are independent, with sign $`S_i\in\{-1,0,1\}`$. Let

```math
P(S_i=1)=\theta\beta,\qquad P(S_i=-1)=\theta(1-\beta),\qquad P(S_i=0)=1-\theta,
```

with $`\theta,\beta\in[0,1]`$, and $`\Delta=E S_i=\theta(2\beta-1)`$. Let $`X`$ be the number of pairs with $`S_i=1`$ and $`M`$ the number with $`S_i\ne0`$. So $`M\sim\mathrm{Bin}(n,\theta)`$ and, given $`M`$, $`X\sim\mathrm{Bin}(M,\beta)`$.

$`\mathrm{Beta}(0,c)`$ is the point mass at 0 and $`\mathrm{Beta}(c,0)`$ the point mass at 1, for $`c>0`$. For observed $`(x,m)`$ let

* $`T_L\sim\mathrm{Beta}(m,n-m+1)`$ and $`T_U\sim\mathrm{Beta}(m+1,n-m)`$,
* $`B_L\sim\mathrm{Beta}(x,m-x+1)`$ and $`B_U\sim\mathrm{Beta}(x+1,m-x)`$,

independent within each product used. Fix $`0<\alpha<1`$ and let $`q(r,W)=\inf\{w:P(W\le w)\ge r\}`$. The one-sided sign-test p-values are $`p_U=P(B_U\ge\frac12)`$ and $`p_L=P(B_L\le\frac12)`$. The paper's one-sided limits (its equations 7 and 9) are

```math
U(x,m)=\begin{cases}q(1-\alpha,\ T_U(2B_U-1)) & \text{if } p_U>\alpha,\\ q(1-\alpha,\ T_L(2B_U-1)) & \text{if } p_U\le\alpha,\end{cases}
\qquad
L(x,m)=\begin{cases}q(\alpha,\ T_U(2B_L-1)) & \text{if } p_L>\alpha,\\ q(\alpha,\ T_L(2B_L-1)) & \text{if } p_L\le\alpha.\end{cases}
```

The central interval at two-sided level $`\alpha`$ is $`[L,U]`$ with $`\alpha/2`$ on each side.

**Theorem 1.** For every $`n\ge1`$, every $`0<\alpha<1`$ and every $`\theta,\beta\in[0,1]`$,

```math
P(\Delta>U(X,M))\le\alpha\qquad\text{and}\qquad P(\Delta<L(X,M))\le\alpha .
```

Hence the central two-sided interval at level $`\alpha`$ covers $`\Delta`$ with probability at least $`1-\alpha`$.

Define the **limit that never switches**, $`G(x,m)=q(1-\alpha,\ T_U(2B_U-1))`$ for every $`(x,m)`$, with no change to $`T_L`$.

**Theorem 2.** For every $`n`$ and $`\alpha`$:

* **(a)** $`P(\Delta>G(X,M))\le\alpha`$ for all $`\theta,\beta`$.
* **(b)** $`G\le U`$ everywhere, with $`G=U`$ if $`p_U\ge\alpha`$ and $`G<U`$ if $`p_U<\alpha`$.
* **(c)** $`G`$ is compatible with the one-sided sign test: $`G\le0`$ if and only if $`p_U\le\alpha`$. (When $`p_U=\alpha`$ exactly, both limits equal 0, so the interval still contains 0. The published interval behaves the same way.)

The mirror statements hold for the lower limit.

$`G`$ is Gaffke's interval (2005) for a variable with values $`-1,0,1`$. That interval is known and has software (Abraham, [arXiv:2611.29512](https://arxiv.org/abs/2611.29512), package `gaffke`). What we add is the comparison with the melded interval and with the sign test. We do not claim that $`G`$ is as short as possible, and in general it is not: see the [README](README.md#exact-statements).

**Proposition 3 (the level is sharp).** For every $`n`$ and $`\alpha`$ the supremum of $`P(\Delta>U(X,M))`$ over $`(\theta,\beta)\in(0,1)^2`$ equals $`\alpha`$. The same holds for $`G`$.

"Sharp" means that for some parameters the error comes as close to $`\alpha`$ as you like. It does not mean that the interval cannot be shortened for some outcomes.

## 2. Reduction to one probability

For a real $`D`$ and signs $`s\in\{-1,0,1\}^n`$ with $`x`$ entries $`+1`$ and $`m-x`$ entries $`-1`$, let $`E_0,\ldots,E_n`$ be independent $`\mathrm{Exp}(1)`$ variables and

```math
K_D(s)=P\Bigl\{(1-D)E_0+\sum_{i}(s_i-D)E_i\ge0\Bigr\}.\qquad\text{(1)}
```

**Lemma 1.** $`K_D(s)=P(T_U(2B_U-1)\ge D)`$.

*Proof.* Let $`G_1`$ be $`E_0`$ plus the $`E_i`$ with $`s_i=1`$, let $`G_2`$ be the sum of the $`E_i`$ with $`s_i=-1`$, and $`G_3`$ the sum of the $`E_i`$ with $`s_i=0`$. These are independent Gamma variables with shapes $`x+1`$, $`m-x`$, $`n-m`$ (shape 0 meaning the constant 0). Put $`B=G_1/(G_1+G_2)`$ and $`T=(G_1+G_2)/(G_1+G_2+G_3)`$. By the usual beta-gamma fact $`B\sim\mathrm{Beta}(x+1,m-x)`$ and $`T\sim\mathrm{Beta}(m+1,n-m)`$ are independent, including the degenerate cases. This works because the shapes match: $`(x+1)+(m-x)=m+1`$. Then $`T(2B-1)=(G_1-G_2)/(G_1+G_2+G_3)`$. This is at least $`D`$ exactly when $`(1-D)G_1-(1+D)G_2-DG_3\ge0`$, which is the event in (1). ∎

**Lemma 2.** Let $`-1<D<1`$. If $`D>U(x,m)`$, then $`K_D(s)\le\alpha`$. If $`D>G(x,m)`$, then $`K_D(s)\le\alpha`$.

*Proof.* Write $`W_U=T_U(2B_U-1)`$ and $`W_L=T_L(2B_U-1)`$. If $`D>q(1-\alpha,W)`$ then $`P(W\ge D)\le P(W>q(1-\alpha,W))\le\alpha`$. With $`W=W_U`$ this gives the claim for $`G`$, and the claim for $`U`$ when $`p_U>\alpha`$.

Now let $`p_U\le\alpha`$, so $`U=q(1-\alpha,W_L)`$ and $`P(W_L\ge D)\le\alpha`$.

* If $`D\ge0`$: $`T_U>0`$ almost surely, so $`K_D(s)=P(W_U\ge D)\le P(W_U\ge0)=P(B_U\ge\frac12)=p_U\le\alpha`$.
* If $`D<0`$: $`T_L`$ is stochastically smaller than $`T_U`$, because $`\mathrm{Beta}(m,n-m+1)`$ and $`\mathrm{Beta}(m+1,n-m)`$ are the laws of consecutive order statistics of $`n`$ uniform variables, with the conventions 0 and 1 at the ends. Couple them with $`T_L\le T_U`$, independently of $`B_U`$. Suppose $`W_U\ge D`$. Either $`2B_U-1\ge0`$ and $`W_L\ge0>D`$, or $`2B_U-1<0`$ and $`W_L\ge W_U\ge D`$. So $`K_D(s)=P(W_U\ge D)\le P(W_L\ge D)\le\alpha`$. ∎

So Theorem 1 (upper limit) and Theorem 2(a) follow from the next statement, used with $`D=\Delta`$.

**Theorem 4.** If $`S_1,\ldots,S_n`$ are as in section 1 with mean $`\Delta`$ and $`-1<\Delta<1`$, then $`P(K_\Delta(S)\le\alpha)\le\alpha`$ for every $`\alpha\in(0,1)`$.

The two remaining values are trivial. $`\Delta=1`$ forces $`X=M=n`$, where $`T_U=B_U=1`$ and $`U=G=1`$. And $`\Delta=-1`$ is never above a limit, since all limits are at least $`-1`$.

**Case $`\Delta=0`$.** By Lemma 1, $`K_0(S)=P(B_U\ge\frac12)=P(\mathrm{Bin}(M,\frac12)\le X)`$ with $`X`$ held fixed, the sign-test p-value. Either $`\theta=0`$, so $`M=0`$ and $`K_0=1`$, or $`\beta=\frac12`$ and, given $`M`$, $`X\sim\mathrm{Bin}(M,\frac12)`$. A p-value of the form $`F(X)`$, with $`F`$ the distribution function of $`X`$, satisfies $`P(F(X)\le\alpha)\le\alpha`$. Average over $`M`$. Done.

From now on $`\Delta\in(-1,1)`$ is not zero.

## 3. Splitting into two-point laws

**Lemma 3.** The law of $`S_i`$ is a mixture of two laws on two points, each with mean $`\Delta`$:

* type A on $`\{-1,1\}`$, with $`P(-1)=(1-\Delta)/2`$;
* type B on $`\{0,1\}`$ with $`P(1)=\Delta`$, if $`\Delta>0`$; on $`\{-1,0\}`$ with $`P(-1)=-\Delta`$, if $`\Delta<0`$.

*Proof.* Write $`a,b,c`$ for the probabilities of $`1,-1,0`$, so $`a-b=\Delta`$ and $`a+b+c=1`$. If $`\Delta>0`$, take weights $`2b/(1-\Delta)`$ for A and $`c/(1-\Delta)`$ for B. They sum to 1 because $`2b+c=1-\Delta`$. They give $`P(-1)=b`$ and $`P(0)=(1-\Delta)\cdot c/(1-\Delta)=c`$. If $`\Delta<0`$, take $`2a/(1+\Delta)`$ and $`c/(1+\Delta)`$. They sum to 1 because $`2a+c=1+\Delta`$. They give $`P(1)=a`$ and $`P(0)=c`$. ∎

Draw the $`n`$ types independently first. Given the types, the $`S_i`$ are independent with two-point laws of mean $`\Delta`$. It is therefore enough to prove Theorem 4 given the types, and then average.

Fix the types. Let $`h_i>l_i`$ be the two values of $`S_i`$ and set

```math
a_i=\frac{h_i-\Delta}{1-\Delta},\qquad b_i=\frac{\Delta-l_i}{1-\Delta},\qquad p_i=\frac{a_i}{a_i+b_i}.
```

Then $`P(S_i=l_i)=(h_i-\Delta)/(h_i-l_i)=p_i`$. Also $`b_i>0`$ and $`0<a_i\le1`$:

* $`\Delta>0`$: $`h_i=1`$ for both types, so **every $`a_i=1`$**.
* $`\Delta<0`$: $`a_i=1`$ for type A and $`a_i=-\Delta/(1-\Delta)<1`$ for type B.

Number the pairs so that $`a_1\ge a_2\ge\cdots\ge a_n`$ ($`K`$ is symmetric in the pairs). For $`k\le n`$ and a set $`A`$ of indices in $`[k]=\{1,\ldots,k\}`$, let

```math
K_k(A)=P\Bigl\{E_0+\sum_{i\in[k]\setminus A}a_iE_i\ \ge\ \sum_{i\in A}b_iE_i\Bigr\}.\qquad\text{(2)}
```

Dividing (1) by $`1-\Delta`$ shows $`K_\Delta(S)=K_n(A)`$ with $`A=\{i:S_i=l_i\}`$. The set $`A`$ has the product law $`\pi_n`$, in which $`i`$ belongs to $`A`$ with probability $`p_i`$. Moving an index into $`A`$ moves a nonnegative term from the left of (2) to the right, so $`K_k`$ is nonincreasing in $`A`$, and $`K_k(\emptyset)=1`$. It remains to show

```math
P(K_n(A)\le\alpha)\le\alpha\quad\text{when }A\sim\pi_n.\qquad\text{(3)}
```

## 4. Proof of (3): the argument of Vlassis and Thomas

**Chains.** A $`k`$-chain is a sequence $`\emptyset=S_0\subset S_1\subset\cdots\subset S_k=[k]`$ of sets growing by one index at a time. (From here on $`S_j`$ is a set, no longer a sign.) Its *chain measure* puts mass $`K_k(S_j)-K_k(S_{j+1})`$ on $`S_j`$ for $`j<k`$ and mass $`K_k(S_k)`$ on $`S_k`$. The masses are nonnegative and sum to $`K_k(\emptyset)=1`$, and the mass of $`\{S_j,\ldots,S_k\}`$ is $`K_k(S_j)`$. For $`k=n`$, the sets of the chain with $`K_n\le\alpha`$, if there are any, are a final segment $`S_j,\ldots,S_n`$. Its mass is $`K_n(S_j)\le\alpha`$. So (3) holds under every chain measure, and hence under every mixture of them.

The event $`\{K_n(A)\le\alpha\}`$ is increasing in $`A`$. So (3) follows once we show:

**Claim.** For each $`k`$ there is a mixture $`\sigma_k`$ of $`k`$-chain measures with $`E_{\pi_k}h\le E_{\sigma_k}h`$ for every increasing function $`h`$ of the set.

Induct on $`k`$. For $`k=0`$ both sides are the point mass at the empty set. For the step from $`k-1`$ to $`k`$, take a $`(k-1)`$-chain $`S_0,\ldots,S_{k-1}`$ with chain measure $`\nu`$, and put $`H_j=S_j\cup\{k\}`$. For $`J=0,\ldots,k-1`$ let $`C_J`$ be the $`k`$-chain $`S_0,\ldots,S_J,H_J,H_{J+1},\ldots,H_{k-1}`$.

**Lemma 4 (transport).** There are probabilities $`\lambda_0,\ldots,\lambda_{k-1}`$, summing to 1, such that the mixture $`\bar\nu`$ of the chain measures of $`C_J`$ with weights $`\lambda_J`$ satisfies, for $`0\le j<k`$,

```math
\bar\nu(\{S_j,H_j\})=\nu(\{S_j\})\qquad\text{and}\qquad \bar\nu(\{H_j\})\ge p_k\,\nu(\{S_j\}).\qquad\text{(4)}
```

*Lemma 4 gives the step.* Adding $`k`$ independently with probability $`p_k`$ to a set drawn from $`\nu`$ puts mass $`\nu(\{S_j\})`$ on the pair $`\{S_j,H_j\}`$, with a share $`p_k`$ on $`H_j`$. By (4), $`\bar\nu`$ puts the same mass on the pair and at least as much on the larger set, so it has a larger or equal mean for every increasing $`h`$. Given increasing $`h`$ on subsets of $`[k]`$, let $`g(T)=(1-p_k)h(T)+p_kh(T\cup\{k\})`$, which is increasing on subsets of $`[k-1]`$. Then $`E_{\pi_k}h=E_{\pi_{k-1}}g\le E_{\sigma_{k-1}}g`$. The right side is a mixture, over chains, of the mean of $`h`$ under $`\nu`$ with $`k`$ added independently, which is at most the same mixture of the means $`E_{\bar\nu}h`$. That last mixture of $`k`$-chain measures is $`\sigma_k`$. This proves the Claim.

*Proof of Lemma 4.* Write $`c=a_k`$, $`d=b_k`$, $`E=E_k`$. For $`0\le j<k`$ let

```math
R_j=E_0+\sum_{i\in[k-1]\setminus S_j}a_iE_i-\sum_{i\in S_j}b_iE_i,
```

so that, with $`E`$ independent of $`R_j`$,

```math
K^0_j:=K_{k-1}(S_j)=P(R_j\ge0),\qquad K^-_j:=K_k(S_j)=P(R_j+cE\ge0),\qquad K^+_j:=K_k(H_j)=P(R_j-dE\ge0).
```

*Step 1: the weights.* Since $`P(E>t)=e^{-t}`$ for $`t\ge0`$,

```math
K^0_j-K^+_j=E\bigl[e^{-R_j/d};\,R_j\ge0\bigr],\qquad K^-_j-K^0_j=E\bigl[e^{R_j/c};\,R_j<0\bigr].\qquad\text{(5)}
```

Their sum $`K^-_j-K^+_j`$ is the mean of a positive variable, so it is positive. Let

```math
\theta_j=\frac{K^0_j-K^+_j}{K^-_j-K^+_j}\in[0,1],\qquad \theta_k=0,\qquad \lambda_J=\theta_J-\theta_{J+1}.
```

(These $`\theta_j`$ are unrelated to the parameter $`\theta`$.) $`R_0\ge0`$ gives $`\theta_0=1`$, so the $`\lambda_J`$ sum to 1. Also $`\sum_{J\ge j}\lambda_J=\theta_j`$.

*Step 2: $`\lambda_J\ge0`$.* For $`J=k-1`$ this is $`\theta_{k-1}\ge0`$. Let $`j<k-1`$. By (5), cross-multiplying, $`\theta_j\ge\theta_{j+1}`$ is equivalent to

```math
(K^0_j-K^+_j)(K^-_{j+1}-K^0_{j+1})\ge(K^0_{j+1}-K^+_{j+1})(K^-_j-K^0_j),
```

that is, with $`f_j`$ the density of $`R_j`$, to

```math
\int_{x\ge0}\int_{z<0}e^{-x/d+z/c}\,\bigl[f_j(x)f_{j+1}(z)-f_{j+1}(x)f_j(z)\bigr]\,dz\,dx\ge0 .
```

It is enough that $`f_j(x)f_{j+1}(z)\ge f_{j+1}(x)f_j(z)`$ for $`x\ge z`$. Let $`i`$ be the index added from $`S_j`$ to $`S_{j+1}`$. Then $`R_j=Y+a_iE_i`$ and $`R_{j+1}=Y-b_iE_i`$, with $`Y`$ independent of $`E_i`$. $`Y`$ contains $`E_0`$, so it has a density $`\varphi`$, and $`\varphi`$ is log-concave, being a convolution of log-concave densities (exponential densities and their reflections). So

```math
f_j(x)=\int_{r>0}\varphi(x-r)\,\frac{e^{-r/a_i}}{a_i}\,dr,\qquad f_{j+1}(z)=\int_{s>0}\varphi(z+s)\,\frac{e^{-s/b_i}}{b_i}\,ds .
```

It is enough that $`\varphi(x-r)\varphi(z+s)\ge\varphi(z-r)\varphi(x+s)`$ for $`r,s\ge0`$ and $`x\ge z`$. The points $`x-r`$ and $`z+s`$ both lie between $`z-r`$ and $`x+s`$, and both pairs have the same sum. For log-concave $`\varphi`$ the product over the inner pair is at least the product over the outer pair. This is the inequality.

*Step 3: the equality in (4).* It is enough to compare tails: $`\sum_{i\ge j}\bar\nu(\{S_i,H_i\})`$ should be $`K^0_j`$. In $`C_J`$ with $`J\ge j`$ the sets $`S_i,H_i`$ with $`i\ge j`$ are $`S_j`$ and everything after it, of mass $`K_k(S_j)=K^-_j`$. With $`J<j`$ they are $`H_j`$ and everything after it, of mass $`K^+_j`$. So the tail is $`\theta_jK^-_j+(1-\theta_j)K^+_j`$, which equals $`K^0_j`$ by the definition of $`\theta_j`$.

*Step 4: the inequality in (4).* Extend to $`j=k`$: let $`R_k`$ be $`R_{k-1}`$ with $`E_0`$ replaced by $`-E_0`$. Then $`R_k<0`$, so $`K^0_k=K^+_k=0`$, $`K^-_k>0`$, and $`\theta_k=0`$ fits the formula. In $`C_J`$ the set $`H_j`$ is present exactly when $`J\le j`$, and has mass $`K^+_j-K^+_{j+1}`$. So $`\bar\nu(\{H_j\})=(1-\theta_{j+1})(K^+_j-K^+_{j+1})`$. Also $`\nu(\{S_j\})=K^0_j-K^0_{j+1}`$. As $`p_k=c/(c+d)`$, we must show

```math
(c+d)(1-\theta_{j+1})(K^+_j-K^+_{j+1})\ge c\,(K^0_j-K^0_{j+1}).\qquad\text{(6)}
```

Write $`R_j=Y+aE'`$ and $`R_{j+1}=Y-bE'`$, where $`(E',a,b)=(E_i,a_i,b_i)`$ as in Step 2 if $`j<k-1`$, and $`(E',a,b)=(E_0,1,1)`$ if $`j=k-1`$. For real $`v`$ consider $`R_j+vE`$ and $`R_{j+1}+vE`$. Let $`N=E'+E`$ and $`V=E'/N`$. Then $`V`$ is uniform on $`[0,1]`$ and independent of $`(Y,N)`$. Given $`y=Y/N`$, the event $`R_j+vE\ge0`$ says $`aV+v(1-V)\ge-y`$, where the left side is uniform between $`v`$ and $`a`$. With $`u^+=\max(u,0)`$,

```math
(a-v)\,P(R_j+vE\ge0\mid Y,N)=(y+a)^+-(y+v)^+,
```

```math
(b+v)\,P(R_{j+1}+vE\ge0\mid Y,N)=(y+v)^+-(y-b)^+,
```

the second in the same way with $`-b`$ in place of $`a`$ (they hold trivially if $`v=a`$ or $`v=-b`$). Adding, the terms with $`v`$ cancel. So $`(a-v)P(R_j+vE\ge0)+(b+v)P(R_{j+1}+vE\ge0)`$ does not depend on $`v`$. Taking $`v=c,0,-d`$:

```math
(a-c)K^-_j+(b+c)K^-_{j+1}=aK^0_j+bK^0_{j+1}=(a+d)K^+_j+(b-d)K^+_{j+1}.
```

Rearranged,

```math
(c+d)(K^+_j-K^+_{j+1})=(a-c)(K^-_j-K^+_j)+(b+c)(K^-_{j+1}-K^+_{j+1}),
```

```math
c\,(K^0_j-K^0_{j+1})=(a-c)(K^-_j-K^0_j)+(b+c)(K^-_{j+1}-K^0_{j+1}).
```

Multiply the first by $`1-\theta_{j+1}`$ and subtract the second. By definition $`(1-\theta_j)(K^-_j-K^+_j)=K^-_j-K^0_j`$ for every $`j`$, so the $`(b+c)`$ terms cancel and

```math
\text{left side of (6)}-\text{right side of (6)}=(a-c)(\theta_j-\theta_{j+1})(K^-_j-K^+_j).\qquad\text{(7)}
```

Here $`\theta_j\ge\theta_{j+1}`$ by Step 2 and $`K^-_j>K^+_j`$ by Step 1. Also $`a\ge c`$: for $`j<k-1`$ because $`a=a_i`$ with $`i<k`$ and the $`a`$'s are in decreasing order, and for $`j=k-1`$ because $`a=1\ge a_k`$. So (7) is nonnegative. ∎

This proves (3), Theorem 4, the upper half of Theorem 1, and Theorem 2(a).

**Remark ($`\Delta>0`$).** Then every $`a_i`$ is 1, (7) is zero, and all the inequalities in the induction are equalities: the product law $`\pi_n`$ is exactly a mixture of chain measures. So for $`\Delta>0`$ the ordering of the pairs and the notion of domination are not needed.

## 5. The lower limit and the two-sided interval

Swap the roles of $`+1`$ and $`-1`$: $`S_i\to-S_i`$, $`x\to m-x`$, $`\Delta\to-\Delta`$. Since $`1-B_U(m-x,m)`$ has the law of $`B_L(x,m)`$, we get $`p_L(x,m)=p_U(m-x,m)`$, and $`T(2B_L(x,m)-1)`$ has the law of $`-T(2B_U(m-x,m)-1)`$ for $`T=T_L`$ or $`T_U`$. In each case where it is used, the law of $`T(2B-1)`$ is either a point mass or continuous with a distribution function that is strictly increasing on the interval carrying it, so quantiles are unique and $`q(\alpha,-W)=-q(1-\alpha,W)`$. ($`T_L`$ with $`m=0`$, the only way to get an atom at 0, is never used: $`m=0`$ gives $`p_U=p_L=1>\alpha`$.) Hence $`L(x,m)=-U(m-x,m)`$, and $`P(\Delta<L(X,M))`$ is the upper error at the swapped parameters, at most $`\alpha`$. The two-sided claim is the sum of two errors of at most $`\alpha/2`$. This completes Theorem 1.

## 6. Theorem 2(b), (c) and Proposition 3

**(b)** If $`p_U>\alpha`$, $`G=U`$ by definition. If $`p_U\le\alpha`$ then $`m\ge1`$ and $`x<m`$. The coupling in Lemma 2 gives $`P(W_L\ge w)\ge P(W_U\ge w)`$ for $`w<0`$. It is strict for $`-1<w<0`$: given $`B_U=u<(1+w)/2`$, which has positive probability, the threshold $`t=-w/(1-2u)`$ lies in $`(0,1)`$, and there $`P(T_L\le t)>P(T_U\le t)`$, the difference being $`P(\mathrm{Bin}(n,t)=m)>0`$. Both laws are continuous, with $`P(W\ge0)=p_U`$. If $`p_U=\alpha`$, both quantiles are 0. If $`p_U<\alpha`$, then $`-1<U<0`$ and $`P(W_L\ge U)=\alpha>P(W_U\ge U)`$, so $`G<U`$.

**(c)** $`G\le0`$ if and only if $`P(W_U>0)\le\alpha`$. As $`T_U>0`$ almost surely, $`P(W_U>0)=P(B_U>\frac12)=p_U`$, since $`B_U`$ has no atom at $`\frac12`$.

**Proposition 3.** Take $`\beta=1`$, so $`S_i\in\{0,1\}`$, $`X=M\sim\mathrm{Bin}(n,\theta)`$ and $`\Delta=\theta`$. Here $`B_U=1`$ and $`p_U=1>\alpha`$, so $`U(m,m)=G(m,m)=q(1-\alpha,\mathrm{Beta}(m+1,n-m))`$, increasing in $`m`$. For $`m=n-1`$ it is $`t=(1-\alpha)^{1/n}`$, and for $`m=n`$ it is 1. For $`\Delta=\theta`$ slightly above $`t`$, the error is $`P(M\le n-1)=1-\theta^n`$, which tends to $`\alpha`$ as $`\theta`$ decreases to $`t`$. To stay inside $`(0,1)^2`$, fix $`\Delta`$ slightly above $`t`$: the set of outcomes in error depends only on $`\Delta`$, and its probability is continuous along $`\theta(2\beta-1)=\Delta`$ as $`\beta`$ increases to 1. With Theorem 1 the supremum is $`\alpha`$. ∎

## 7. What was checked by machine

These are sanity checks. The proof does not use them.

* `checks/verify_exact.py 16 5` (rational arithmetic, output in [results-exact.txt](checks/results-exact.txt)). Every level at once: $`P(K\le k)\le k`$ for the value $`k`$ at each outcome, in 238,128 combinations of outcome, $`\theta`$ and $`\Delta`$ with $`n\le16`$. Lemma 4, equation (4), the monotone weights and the equality for $`a_i=1`$ were rebuilt from the definitions on 330 random chains with $`k\le5`$. Dropping the extra term $`E_0`$ makes the same test fail, as it should.
* `checks/verify_definition.py` (floating point, straight from the paper's equation 7, without section 2, output in [results-definition.txt](checks/results-definition.txt)). Ten levels from 0.005 to 0.99, $`n=1,2,3,6,12,26`$: no error above the level, the worst within $`2.1\cdot10^{-8}`$ of it (the search sits $`10^{-8}`$ above each limit).

## 8. Scope

* The theorem is about the exact limits. The function `mcnemarExactDP` in the R package exact2x2 1.7.0 uses the same construction (its source was read, not run) but finds the limits with R's `uniroot` at its default tolerance, about $`1.2\cdot10^{-4}`$, with no outward rounding. It also integrates numerically. The paper (version 1.6.4) reports errors above the level by less than $`3.2\cdot10^{-5}`$ at $`n=71`$ and $`72`$, "probably due to computer numerical integration rounding error". The root-search tolerance could also produce errors of that size. We did not test which it was.
* The theorem is about this one interval, not about melding in general. Melded intervals for a difference of quantiles from two independent samples can undercover (Frey and Zhang, [doi:10.1080/00031305.2023.2257253](https://doi.org/10.1080/00031305.2023.2257253); abstract read only).
* Nothing here says which exact interval to use. The paper reports that Wang's interval is narrower than the melded one in every case at $`n=26`$.

## 9. Pairs that are not alike

See [pairs-not-alike.md](pairs-not-alike.md).
