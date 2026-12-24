# The worst drawer of shoes, for every number of colours

**Status (24 December 2026): AI-generated, read by two AI referees, later program changes by a third, no human review.** Written by an AI agent (Claude). A first fresh AI referee (also Claude) read all of it, had five passages corrected, reran the shorter computations in full and the long ones for samples of $`n`$ ([report](audit-every-n-1/AUDIT.md)). A second one, on our other machine, again followed every step and found no wrong step ([report](audit-every-n-2/AUDIT.md)). It reran the first programs for Sections 3, 4, 5 and 7 over their full ranges and covered Section 6 for the whole range with a program of its own. It did not rerun the ball arithmetic behind the constants of Section 8. The third read only the program changes made after that ([report](audit-every-n-3/AUDIT.md)).

The proof has parts on paper and parts done by computer in interval arithmetic. Every computed part was certified by two programs that share no code, except the constants of Section 8, where the second computation gives floating-point values only (Section 9). For $`n\le114`$ in Section 3 and for $`m>3086`$ in Section 6 the second program first covered too little; the referee repaired the first and wrote a new program for the second, and both pass. After the second report we changed several programs once more. A third AI referee (also Claude) then read these changes line by line, found them correct, and reran the changed programs partly in full and partly on samples (Section 9). That referee's small corrections to the programs are in. Nothing here is in Lean.

This settles the first three questions of the older list in [CONJECTURES.md](CONJECTURES.md). The first is the analogue for shoes of Conjecture 2 of Arratia and DeSalvo ([arXiv:1211.6486v2](https://arxiv.org/abs/1211.6486v2)). The paper does not conjecture it: "we do not have evidence for the analog of Conjecture 2" (Section 9.2 there). Labels such as Lemma S1, (B2) and Theorem B refer to [proof.md](proof.md).

## 1. Statement

There are finitely many colours $`i`$ with weights $`p_i\ge0`$, $`\sum p_i=1`$. Shoes are drawn independently, alternately left, right, left, right, …, and each has colour $`i`$ with chance $`p_i`$. $`Y`$ is the colour of the first match, that is, of the shoe that first agrees in colour with an earlier shoe of the other side. $`X`$ is the colour of a random matching pair: $`P(X=i)=X_i=p_i^2/s_2`$, $`s_2=\sum p_i^2`$. Write $`X(S)`$, $`Y(S)`$ for the chances of a set $`S`$ of colours, $`Y_i=P(Y=i)`$, and

```math
D(p)=d_{TV}(X,Y)=\max_S\,[X(S)-Y(S)],\qquad\text{reached at }S=\{i:X_i>Y_i\}.
```

$`p(n,x)`$ is the distribution on $`n+1`$ colours with one *special* colour of weight $`x`$ and $`n`$ colours of weight $`(1-x)/n`$.

**Theorem 1.** For every $`n\ge1`$, the maximum $`M_n`$ of $`D`$ over all distributions on $`n+1`$ colours is attained, and every distribution that attains it is some $`p(n,x)`$ with $`1/(n+1)<x<1`$, up to the names of the colours.

**Corollary 2.** $`M_1<M_2<M_3<\cdots`$.

**Theorem 3.** $`\sqrt n\,(l^*-M_n)\to\kappa'=0.290127165636778\ldots`$, where $`l^*=0.199808674053\ldots`$ is the supremum of $`D`$ over all distributions ([proof.md](proof.md), Theorem B) and $`\kappa'`$ is given in Section 8.

**Theorem 4 (the second question of the older list).** $`Y(x,\beta)>\tilde Y(c)`$ for all $`c>0`$ and $`0<\beta\le1`$. Definitions and proof are in Section 10, which does not use Sections 3–9.

*Not claimed:* that the best $`x`$ is unique for each $`n`$, or a proof without a computer.

## 2. Tools

**Notation.** $`M_n`$ exists because $`D`$ is continuous on a compact simplex ($`Y(S)`$ is a uniform limit of polynomials there: no match in $`N`$ draws of each side has chance tending to 0 uniformly on the simplex). It does not decrease in $`n`$, because weight 0 is allowed. $`d_n`$ denotes a certified lower bound of $`D(p(n,x))`$ for one well chosen $`x`$, so $`M_n\ge d_m`$ for all $`m\le n`$.

For a set $`S`$: $`A=\sum_Sp_i^2`$, $`B=\sum_{S^c}p_i^2`$, $`b=\sqrt B`$, $`c=\sqrt{A/B}`$. So $`X(S)=c^2/(1+c^2)`$. A *blank* is a shoe that never matches. When $`S`$ is one colour of weight $`x`$: $`q=1-x`$, $`\beta=B/q^2`$, $`\varepsilon=\sqrt\beta=b/q`$, so $`x=cb`$ and $`x/q=c\varepsilon`$. The colours outside $`S`$ are called ordinary.

From [proof.md](proof.md):

* **(Merge)** Lemmas S1 and S2. If some colours of $`S`$ are replaced by one colour of weight $`\sqrt{\sum p_i^2}`$ plus a blank, $`Y(S)`$ does not increase, whatever the other colours are.
* **(One)** Lemmas S1 to S4. $`D_S:=X(S)-Y(S)\le X(S)-Y(\sqrt A,\beta)`$ with $`\beta=B/(1-\sqrt A)^2`$ and

```math
Y(x,\beta)=x\sum_{k\ge0}q^k\big[(1+a_k)a_k^k-(1+u_k)u_k^k\big],\quad u_k=q(1-\beta)^k,\ a_k=x+u_k .
```

  All terms are $`\ge0`$. $`Y(x,\beta)`$ decreases in $`\beta`$ and increases in $`x`$.
* **(Far)** Section B2, the bounds for $`c`$ far from the maximum. If $`c\ge4`$ then $`D_S\le4/c^2-1/(1+c^2)`$, which decreases in $`c`$ and is at most $`0.1912`$. If $`c\le0.49`$ then $`D_S\le X(S)\le0.1937`$.

**Blanking.** Turn part of the weight of a colour $`a`$ into blank. A match in $`a`$ can only come later and all other matches stay where they are. So $`Y_a`$ does not increase, and if $`a\in S`$, $`Y(S)`$ does not increase.

**Basic formula.** Let one colour have weight $`x`$, and let the rest (weight $`q`$) be any ordinary colours and blanks. Let $`w=w(R_k)`$ be the total weight of the different ordinary colours among $`k`$ right shoes drawn from the rest, and

```math
G_j(w)=(1-w)^j-(q-w)^j,\qquad T_{jk}=q^k\,E\,G_j(w(R_k)),\qquad g_k=G_k+G_{k+1}.
```

$`T_{jk}`$ is the chance that $`k`$ right shoes have no special one, $`j`$ left shoes have at least one, and there is no ordinary match among them. The first match is special and completed by the $`(k+1)`$-st right shoe with chance $`xT_{k+1,k}`$, and by the $`(k+1)`$-st left shoe, by symmetry between the sides, with chance $`xT_{kk}`$. So

```math
Y_0=x\sum_{k\ge0}(T_{k+1,k}+T_{kk})=x\sum_{k\ge0}q^k\,E\,g_k(w(R_k)),\quad g_k(w)=(1-w)^k(2-w)-(q-w)^k(1+q-w).\qquad\text{(2.1)}
```

$`g_k`$ is convex and decreasing on $`[0,q]`$, and $`E\,w=\sum p_i(1-(1-p_i/q)^k)\le q(1-(1-\beta)^k)`$ (Jensen). This gives (One) again.

**Plan.** Let $`p`$ be a maximiser on $`n+1`$ colours and $`S=\{X_i>Y_i\}`$. $`D(p)=M_n>0`$, so $`S\ne\emptyset`$, $`A,B>0`$, and $`S`$ has no colour of weight 0. Section 3 shows $`|S|=1`$. Section 4 locates $`x`$ and $`\beta`$. Section 5 shows that all positive ordinary weights are equal. Section 6 shows that no weight is 0. Then $`p=p(n,x)`$. For $`n=1`$: if $`|S|=2`$ then $`D=0`$, so $`|S|=1`$ and there is one ordinary colour, and we are done. From now on $`n\ge2`$.

## 3. $`S`$ has only one colour

Suppose $`|S|\ge2`$. Let $`x=\max_Sp_i`$, $`m=|S|-1`$, and $`h=(\sum p_i^2)^{1/2}`$ over the other $`m`$ colours of $`S`$.

**Two large colours.** Let $`a`$ and $`x`$ be weights of two colours, $`g=1-a-x`$, $`M=1-a`$, and let the rest have square sum at most $`B`$ (blanks allowed). By (2.1) for the colour $`a`$, $`Y_a=a\sum_k\sum_{\text{words}}g_k(w)`$, over words of $`k`$ right shoes without $`a`$ (total mass $`M^k`$; here $`q=M`$ in $`g_k`$ and $`w`$ includes the weight $`x`$ if $`x`$ is seen). Words without $`x`$ have mass $`g^k`$ and mean $`w`$ at most $`g(1-(1-B/g^2)^k)`$. In words with $`x`$ the mean of $`w`$ is at most $`x+g(1-f)`$ with

```math
f=\max\Big\{(1-B/g^2)^{k-1},\ \frac{(M-B/g)^k-(g-B/g)^k}{M^k-g^k}\Big\},
```

because colour $`i`$ is missing from a word with $`x`$ with chance $`[(M-p_i)^k-(g-p_i)^k]/(M^k-g^k)`$, which is convex in $`p_i`$ (Jensen with weights $`p_i/g`$; blanks count as $`p_i=0`$), and because such a word has at most $`k-1`$ other shoes. As $`g_k`$ is convex and decreasing,

```math
Y_a\ \ge\ Y^1(a;x,B):=a\sum_k\big[M^kG^{(1)}_k+g^k(G^{(0)}_k-G^{(1)}_k)\big],\qquad\text{(3.1)}
```

where $`G^{(0)}_k,G^{(1)}_k`$ are the values of $`g_k`$ at the two bounds for the mean (or smaller numbers with $`G^{(1)}\le G^{(0)}`$). The sum may be cut off. For small $`a`$ we use $`g_k(w)/a\ge(k+1)(q-w)^k+k(q-w)^{k-1}`$ and get a lower bound for $`Y_a/a^2`$.

By (Merge), applied to the $`m`$ colours of $`S`$ other than the largest,

```math
D(p)\le\frac{x^2+h^2}{x^2+h^2+B}-Y^1(x;h,B)-Y^1(h;x,B).\qquad\text{(3.2)}
```

On a box we use the smallest $`x`$, the smallest $`h`$ and the largest $`B`$ in the two terms $`Y^1`$. This is allowed for their sum: by Blanking applied to both colours of $`S`$, $`Y(S)`$ does not increase when both are lowered. In a bound for a single $`Y_a`$ (Threshold), only $`a`$ is lowered in this way, and the whole range of the other weight $`x`$ in the box is used.

**Threshold.** Let $`\rho=\rho(x,s_2)`$ be such that $`a^2/s_2<Y^1(a;x,s_2-x^2-a^2)`$ for all $`0<a\le\rho`$. Every colour $`a\in S`$ other than the largest has $`a^2/s_2=X_a>Y_a`$, so $`a>\rho`$. Hence $`h>\rho`$ and $`x>\rho`$. $`\rho`$ is found by a first cell $`(0,a_0]`$ with the bound for $`Y_a/a^2`$, and then cells $`[a,a']`$ on which $`Y_a`$ is at least its bound at $`a`$ (Blanking).

**Weight count.** $`h^2/x^2\le m<h^2/\rho^2`$ and $`m\le n-1`$. The $`m`$ colours have total weight at most $`z=\min(h\sqrt m,h^2/\rho)`$ ($`z=h`$ if $`m=1`$). The $`n-m`$ colours outside $`S`$ have weight at least $`1-x-z`$, so $`B(n-m)\ge(1-x-z)^2`$ if $`1-x-z>0`$.

**Split.** $`S`$ can be cut into two groups whose square sums differ by at most $`x^2`$ (add the colours one by one to the smaller group). So the larger square sum lies in $`[A/2,(A+x^2)/2]`$. Merge each group: (3.2) holds with the two new weights in place of $`x`$ and $`h`$.

**Range of $`b`$.** If $`D(p)\ge d`$ then $`c<c_{\max}`$ by (Far), so $`1/(n+1)\le s_2=b^2(1+c^2)`$ and $`b\ge[(n+1)(1+c_{\max}^2)]^{-1/2}`$.

Since the colours outside $`S`$ have total weight at least $`b`$ and those of $`S`$ at least $`x+h`$, only boxes with $`x+h+b\le1`$ matter.

**Computation 3.** No $`(x,h,b)`$ passes all these tests with $`D\ge d`$, in each of these cases (boxes in $`x/b`$, $`h/b`$, $`b`$, covering $`0\le x/b,h/b\le c_{\max}`$):

* $`2\le n\le200`$, one $`n`$ at a time, $`d=d_n`$, $`b\ge0.01`$ (enough: $`c_{\max}\le6.76`$ always and $`c_{\max}=4.16`$ at $`n=200`$, so $`b\ge0.016`$);
* all $`n\ge200`$, $`d=d_{200}=0.18034`$, $`b\ge0.005`$, without the weight count. This settles $`200\le n\le2000`$, where $`b\ge0.0051`$;
* all $`n\ge2000`$, $`d=d_{2000}=0.193431`$, $`b\ge0.001`$, without the weight count;
* all $`n\ge2000`$, same $`d`$, all $`0<b\le0.001`$, with the bounds of Section 7.

So $`|S|=1`$. From now on the special colour is that of $`S`$, with weight $`x`$, and $`D(p)=X_0-Y_0`$. ∎

## 4. Localisation

By (One), $`D(p)\le\hat D:=c^2/(1+c^2)-Y(x,\beta)`$. Here $`\beta\ge1/n`$ by Cauchy, and $`x/q=c\varepsilon`$. We use $`(c,\varepsilon)`$ as coordinates.

**Lemma 4 (computation).** For fixed $`c`$, $`Y`$ increases strictly with $`\varepsilon`$, so $`\hat D`$ decreases, on $`\varepsilon\in[0.1,1]`$, $`c\in[0.26,6.8]`$ and on $`\varepsilon\in[0.018,0.1]`$, $`c\in[0.45,4.5]`$.

*How.* With $`h(y)=(1+y)y^k`$ and $`L=xu_k+2\beta kq(1-\beta)^{k-1}`$,

```math
\frac{\partial Y}{\partial\log\varepsilon}\Big|_c=qY+x\sum_kq^k\big\{h'(a_k)(xq-L)+h'(u_k)L-xk[h(a_k)-h(u_k)]\big\}.
```

On each box in $`(\log\varepsilon,\log c)`$ this is bounded below by its value at the centre minus the half-widths times enclosures of its two partial derivatives. The terms with $`k\ge K`$, $`K\ge70/x`$, are bounded as follows. In the variables $`(\log\varepsilon,\log c)`$ the first derivatives of $`a_k,u_k`$ are at most $`2.25`$ and the second at most $`5.5`$ in absolute value, because $`k\beta(1-\beta)^{k-1}\le1`$. With $`h\le2`$, $`h'\le2k+1`$, $`h''\le2k^2`$, and factors at most $`k`$ and $`k^2+k/4`$ from the derivatives of $`q^k`$, every component of a term is at most $`83k^2q^k\le100k^4q^k`$, and $`\sum_{k\ge K}k^4q^k\le2K^4q^K/x`$.

*Warning.* At fixed $`x`$ the statement is false: for $`c`$ above about $`1.6`$ and small $`\varepsilon`$, $`\hat D`$ increases with $`\beta`$.

**The window for $`n\le3000`$.** Suppose $`D(p)\ge d_n`$. Then $`c`$ lies in the range of Lemma 4: if $`n<100`$, $`c<0.26`$ gives $`X<0.0634<d_2`$ and $`c>6.8`$ gives $`\hat D<0.0654<d_2`$ (Far). If $`n\ge100`$, $`c<0.45`$ gives $`X<0.169<d_{100}`$ and $`c>4.5`$ gives $`\hat D<0.151`$. By Lemma 4, for all $`\varepsilon'\in[n^{-1/2},\varepsilon]`$ we have $`\hat D(c,\varepsilon')\ge\hat D(c,\varepsilon)\ge d_n`$. So:

* $`c`$ lies in the interval $`[c_l,c_r]`$ off which $`\hat D(c,n^{-1/2})<d_n`$ is certified;
* cut $`[c_l,c_r]`$ into short intervals $`I_i`$; if $`\theta_i`$ is such that $`\hat D(c,\sqrt{\theta_i/n})<d_n`$ is certified for all $`c\in I_i`$, then $`c\in I_i`$ implies $`n\beta<\theta_i`$;
* so for $`x`$ in a given interval only those $`i`$ count for which $`c\sqrt\beta=x/q`$ is possible with $`c\in I_i`$ and $`1\le n\beta\le\theta_i`$, and $`n\beta\le\theta(x)`$, the largest $`\min\big(\theta_i,\ n(x/q)^2/(\min I_i)^2\big)`$ over these $`i`$. If no $`i`$ is left, $`x`$ is impossible.

These numbers are computed for each $`n`$. $`\theta:=\max\theta_i`$ is at most $`1.153`$, reached at $`n=3`$, and it is $`1.0068`$ at $`n=3000`$. (One $`\theta`$ for the whole window is not enough: with it the test of Section 5 fails at the right end of the $`x`$-range from $`n=12`$ on.)

**All $`n\ge3000`$.** Let $`\varepsilon_1^2=\theta/3000`$ with the $`\theta`$ of $`n=3000`$, so $`\varepsilon_1<0.01833`$. A maximiser has $`D(p)=M_n\ge M_{3000}\ge d_{3000}`$, so the same two steps for $`n=3000`$ and Lemma 4 give $`\varepsilon<\varepsilon_1`$. Computation U1 (Section 7) gives $`\hat D<d_{3000}=0.194585`$ for all $`\varepsilon\le0.0184`$ and $`c\in[0.49,1.13]\cup[2.35,4]`$. With (Far): $`c\in[1.13,2.35]`$ and $`\varepsilon\le0.0184`$.

If $`p=p(m,x)`$ then $`\beta=1/m`$ exactly, and only the first item is needed, not Lemma 4.

## 5. All positive ordinary weights are equal

Suppose two ordinary colours have weights $`u>v>0`$. Fix $`\sigma=u+v`$ and all other weights, and move $`e=(u-v)^2/4`$. Then $`uv=\sigma^2/4-e`$ and $`s_2=\text{const}+2e`$. Let $`'`$ be $`d/de`$. The present value of $`e`$ is interior, and $`X_0-Y_0\le D\le M_n`$ along the move, with equality at $`p`$. So $`(X_0-Y_0)'=0`$ and $`(X_0-Y_0)''\le0`$ at $`p`$. Since $`X_0=x^2/s_2`$, $`X_0''=8x^2/s_2^3`$, so $`Y_0''\ge8x^2/s_2^3`$. The contradiction is

```math
Y_0''<\frac{8x^2}{s_2^3}.\qquad\text{(5.1)}
```

### 5a. $`2\le n\le3000`$

As $`e`$ and $`w=uv`$ differ by a constant and a sign, $`Y_0''=\partial^2Y_0/\partial w^2`$. Let $`g=q-\sigma`$, $`A'=1-\sigma`$, and let $`\omega(j,k)=g^kE[(A'-W)^j-(g-W)^j]`$, where $`W`$ is the weight of the different colours among $`k`$ shoes drawn from the other $`n-2`$ ordinary colours. Sort by the numbers $`a`$ and $`b'`$ of left and right shoes that have one of the two colours:

```math
Y_0=\text{const}+\sum_{a,b'\ge1}W_{ab'}N_{ab'},\qquad N_{ab'}=u^av^{b'}+u^{b'}v^a,
```

```math
W_{ab'}=x\sum_k\Big[\tbinom{k+1}a\tbinom k{b'}\omega(k+1-a,k-b')+\tbinom ka\tbinom k{b'}\omega(k-a,k-b')\Big]\ge0 .
```

The terms with $`a=0`$ or $`b'=0`$ depend on $`\sigma`$ only.

*Bounds for $`N`$.* With $`m=\min(a,b')`$, $`i=|a-b'|`$: $`N=w^mL_i`$, $`L_i=u^i+v^i`$ (and $`L_0=2`$). Let $`U_j=(u^j-v^j)/(u-v)`$. Then $`\partial_wL_i=-iU_{i-1}\le0`$ and $`\partial_w^2L_i=i\sum_{r+s=i-2}U_rU_s\le i(i-3)^+\sigma^{i-4}`$. So

```math
\partial_w^2N\le m(m-1)w^{m-2}\sigma^i(1+1_{i=0})+w^m\,i(i-3)^+\sigma^{i-4}.
```

If $`m=1`$ and $`i\le6`$, $`\partial_w^2N=2L_i'+wL_i''\le0`$. For $`i\le3`$, $`L_i''=0`$. The other cases, after division by a positive factor, read $`w\le2(\sigma^2-w)`$ for $`i=4`$, $`w\sigma\le\sigma^3-2\sigma w`$ for $`i=5`$, and $`2\sigma^4-9\sigma^2w+4w^2\ge0`$ for $`i=6`$. All hold for $`w\le\sigma^2/4`$.

*Bounds for $`\omega`$.* Let $`\nu_i`$ be the other $`N=n-2`$ weights divided by $`g`$. Let $`o_i`$ be the indicator of "colour $`i`$ is seen" among $`k`$ draws. For $`0\le c_i\le1`$ we have $`E\prod_i(1-c_io_i)\le\prod_i(1-c_iE\,o_i)`$. This is a case of negative association (Joag-Dev and Proschan 1983; Dubhashi and Ranjan 1998), and it has a short proof: the right side minus the left side is affine in each $`c_i`$, so it is smallest at a point with all $`c_i\in\{0,1\}`$. If $`C`$ is the set of the $`i`$ with $`c_i=1`$, it is $`\prod_{i\in C}(1-\nu_i)^k-(1-\sum_{i\in C}\nu_i)^k\ge0`$ there. Also $`(A'-W)^j\le A'^je^{-jW/A'}`$, so

```math
E(A'-W)^j\le A'^j\exp\Big(-\sum_if(\nu_i)\Big),\qquad f(\nu)=\big(1-(1-\nu)^k\big)\big(1-e^{-j\nu g/A'}\big).
```

$`f(\nu)/\nu^2`$ is a product of two positive, decreasing, convex functions, hence convex and decreasing. Jensen with weights $`\nu_i^2`$ gives $`\sum f(\nu_i)\ge\frac1N\cdot(f/\nu^2)(\bar\nu)`$, where $`\bar\nu=(N^{-2}+3V/N+V^{3/2})/(1/N+V)`$ and $`V`$ is an upper bound of $`\sum\nu_i^2-1/N`$ ($`\bar\nu`$ bounds $`\sum\nu_i^3/\sum\nu_i^2`$ and increases with $`V`$). For the subtracted part, $`E(g-W)^j\ge[g(1-1/N-V)^k]^j`$ by Jensen twice.

*Range.* With $`s=\sigma/q-2/n`$ and $`n\beta\le\theta(x)`$ (Section 4; written $`\theta`$ here): $`s^2(\frac12+\frac1N)\le(\theta-1)/n`$ and $`Vg^2/q^2\le(\theta-1)/n-s^2(\frac12+\frac1N)`$. For $`n=2`$ there are no other colours, $`g=0`$.

*Tails.* As $`w\le\sigma^2/4`$, the bound for $`\partial_w^2N`$ is at most $`\sigma^{a+b'-4}h`$ with $`h=m(m-1)4^{2-m}(1+1_{i=0})+i(i-3)^+4^{-m}`$, and $`h=0`$ if $`m=1`$, $`i\le6`$. For $`m\ge2`$, $`h\le a(a-1)b'(b'-1)`$. For $`m=1`$, $`i\ge7`$, $`h\le\frac1{48}l(l-1)(l-2)`$ with $`l=\max(a,b')`$. Also $`\omega(j-a,k-b')\le A'^{j-a}g^{k-b'}`$, $`A'+\sigma=1`$ and $`g+\sigma=q`$. So the binomial theorem gives for $`j\in\{k,k+1\}`$ at most $`j(j-1)k(k-1)q^{k-2}+\frac1{48}[j\,(k)_3q^{k-3}+(j)_3k\,q^{k-1}]`$. The two values of $`j`$ together give at most $`2.1(k+1)^4q^{k-4}`$, so the terms with $`k>K`$ add at most $`3x(k+1)^4q^{k-4}`$ each. If the sums over $`a,b'`$ are cut at $`M'`$, a dropped pair has $`a+b'\ge M'+2`$, so $`\sigma^{a+b'-4}\le2^{-(M'-2)}(2\sigma)^{a+b'-4}`$. The same sums with $`2\sigma`$ in place of $`\sigma`$ give at most $`2.1(k+1)^4(1+\sigma)^{k+1}(q+\sigma)^{k-4}2^{-(M'-2)}`$ for each $`k`$, provided $`q+\sigma\le1`$. The programs cut only for $`n\ge16`$, where this holds. Indeed $`q+\sigma\le1`$ means $`\sigma/q\le x/q`$. Here $`\sigma/q\le\frac2n+\sqrt{2(\theta-1)/n}`$ and $`x/q\ge c/\sqrt n`$, so $`c\ge\frac2{\sqrt n}+\sqrt{2(\theta-1)}`$ is enough. For $`n\ge61`$ the certified $`\theta`$ is at most $`1.0477`$ and the right side is at most $`0.566`$. But $`c\ge0.6`$: if $`c\le0.44`$ then $`D\le X(0.44)<0.1623`$, and if $`0.44\le c\le0.6`$ then by Theorem 4 $`D\le X(0.6)-\tilde Y(0.44)<0.152`$, both less than $`d_{61}=0.1659`$. For $`16\le n\le60`$ it is checked by program.

**Computation 5a.** For each $`n=2,\dots,3000`$, (5.1) holds for all $`(x,s)`$ in the ranges of Section 4 and above.

### 5b. Lemma L: $`n\ge3000`$

Now $`\varepsilon\le0.0184`$ and $`1.13\le c\le2.35`$. Take for $`u`$ the *largest* ordinary weight and for $`v`$ any other positive one, $`v<u`$. Let $`E_k`$ be the mean over $`k`$ draws from the other ordinary colours and blanks (total mass $`g=q-\sigma`$), and $`w`$ the weight of the different colours seen. Sorting right words by which of $`u,v`$ they contain,

```math
T_{jk}=\text{const}+Q(u)+Q(v)-g^kE_k[G_j(w+u)+G_j(w+v)]-\sum_{b'\ge1}\tbinom k{b'}(u^{b'}+v^{b'})g^{k-b'}E_{k-b'}G_j(w+\sigma),
```

```math
Q(y)=Q_{jk}(y)=\sum_{b'}\tbinom k{b'}y^{b'}g^{k-b'}E_{k-b'}G_j(w+y).
```

For smooth $`f`$, $`\frac{d^2}{de^2}[f(\sigma/2+\sqrt e)+f(\sigma/2-\sqrt e)]`$ is $`\frac16`$ times an average of $`f''''`$ over $`[v,u]`$. $`G_j''''\ge0`$ on $`[0,q]`$, and $`y\mapsto y^{b'}`$ has a fourth derivative $`\ge0`$. So the last two groups contribute $`\le0`$, and

```math
T_{jk}''\le\tfrac16\max\Big(0,\sup_{v\le y\le u}Q_{jk}''''(y)\Big).\qquad\text{(5.2)}
```

*Fourth derivative.* $`Q_{jk}'=kQ_{j,k-1}-jQ_{j-1,k}`$, so with $`q_i=Q_{j-i,k-4+i}(y)`$ and $`e_i=(k)_{4-i}(j)_i`$ (falling factorials),

```math
Q''''=e_0q_0-4e_1q_1+6e_2q_2-4e_3q_3+e_4q_4
```

```math
=e_0(q_0-q_1)+3e_2(q_2-q_1)+3e_2(q_2-q_3)+e_4(q_4-q_3)+(e_0+3e_2-4e_1)q_1+(3e_2+e_4-4e_3)q_3 .
```

*Neighbours nearly cancel.* Let $`M=g+y`$, $`W=w+y`$, let $`B'`$ be the square sum of the other ordinary colours, and $`R_{Jk}`$ be $`Q_{Jk}`$ with $`(q-W)^J`$ in place of $`G_J(W)`$. From $`G_{J+1}-G_J=-WG_J+x(q-W)^J`$, from $`0\le MQ_{Jk}-Q_{J,k+1}\le JB'Q_{J-1,k}`$ (one more right shoe), and from the bound $`kB'Q_{J,k-1}`$ for the part of $`\sum WG_J`$ that comes from $`w`$, with $`q_{i+1}=Q_{J,\cdot}`$:

```math
q_i-q_{i+1}\le P_i-N_i+(k+1)B'\Lambda,\qquad q_{i+1}-q_i\le N_i-P_i+(k+1)B'\Lambda,
```

$`P_i=(x+\sigma-y)Q+xR`$, $`N_i=yQ`$, with $`Q,R`$ at the index $`(J,K)=(j-i-1,\,k-4+i)`$, so that $`q_i=Q_{J+1,K}`$ and $`q_{i+1}=Q_{J,K+1}`$, and $`\Lambda=M^\kappa E_\kappa(1-W)^\kappa`$ with $`\kappa=\max(k-5,0)`$. $`\Lambda`$ bounds every $`Q`$ and $`R`$ that occurs, because for $`j\in\{k,k+1\}`$ and $`k\ge4`$ all their indices are $`\ge\kappa`$. Also $`Q_{JK}+R_{JK}=M^KE_K(1-W)^J\le\Lambda`$ and $`\sigma-y\ge0`$, so $`P_i\le(x+\sigma-y)(Q+R)\le(x+\sigma-y)\Lambda`$ and $`N_i\le y\Lambda`$. All $`e_i\le(k+1)^4`$, and the four differences enter with $`P,N,P,N`$ in the weights $`1,3,3,1`$. So they give at most $`(k+1)^4[4(x+\sigma)+8(k+1)B']\Lambda`$.

*The mismatch.* For $`j=k`$ both brackets are $`6k(k-1)`$. For $`j=k+1`$ they are $`k(k-1)(2k+14)`$ and $`-2(k+1)k(k-1)`$. The positive part is at most $`6(k+1)^3`$ in both cases. So for $`j\in\{k,k+1\}`$

```math
Q_{jk}''''\le\Lambda\big\{4(k+1)^4[x+\sigma+2(k+1)B']+6(k+1)^3\big\}.\qquad\text{(5.3)}
```

For $`k\le3`$: $`Q''''=0`$ for $`k\le1`$ and for $`j=k=2`$. It is $`72x`$ for $`(j,k)=(3,2)`$, at most $`216x`$ for $`(3,3)`$ and at most $`864x`$ for $`(4,3)`$. (5.3) allows $`324x`$ and $`1024x`$.

*Conclusion.* $`Y_0''\le\frac x3\sum_k\Lambda\{\cdots\}`$, so (5.1) follows from

```math
\sum_{k\ge2}\Lambda\{\cdots\}<\frac{24x}{s_2^3},\qquad s_2=b^2(1+c^2),\ x=cb.\qquad\text{(5.4)}
```

Let $`\rho^2=(u^2+v^2)/b^2`$ and $`\tau=\kappa b`$. Then $`\rho b\le\sigma\le\sqrt2\rho b`$, $`B'=(1-\rho^2)b^2`$, and all other weights are $`\le u\le\rho b`$. Negative association again gives

```math
\Lambda\le\exp\Big\{-c\tau-\rho\tau-(1-\rho^2)\Big(\frac{1-e^{-\rho\tau}}\rho\Big)^2\Big\}.
```

After division (5.4) reads $`b\cdot F(c,\rho,b)<1`$ with $`F`$ bounded.

**Computation 5b.** For $`b\le0.0184`$, $`c\in[1.1,2.4]`$, $`0\le\rho\le1`$ the left side divided by the right side of (5.4) is at most $`0.386`$. ∎

(In the Poisson limit $`Y_0`$ is exactly concave in $`e`$. That is why the fourth derivative is one order smaller than its terms.)

## 6. No colour has weight 0

By Sections 3 and 5, $`p=p(m,x)`$ with $`m\le n`$, up to zero weights. Suppose $`m<n`$. Multiply all weights by $`1-t`$ and give weight $`t`$ to a colour of weight 0. $`X_0`$ changes by $`O(t^2)`$. To first order in $`t`$ the new colour acts as a blank, and a shoe turned blank replaces $`T_{jk}`$ by $`T_{j-1,k}`$ or $`T_{j,k-1}`$. Collecting terms in (2.1),

```math
\frac{d(X_0-Y_0)}{dt}\Big|_{t=0}=Z:=x\sum_{k\ge0}(k+1)\big[T_{k+1,k}-T_{k,k+1}-T_{k+2,k}+T_{k+1,k+1}\big].
```

If $`Z>0`$, $`p`$ is not a maximiser. For $`p(m,x)`$, with $`u=q/m`$, $`d`$ the number of different ordinary colours among $`k`$ right shoes and $`w=ud`$, one more draw gives $`Z=x\sum_k(k+1)q^kE\Phi_k(w)`$,

```math
\Phi_k=E_1[wx-w^2-(q-w)u]+(q-w)(w+u)(E_1-E_1')+E_2[w(x+w)+(q-w)u]-(q-w)(x+w+u)(E_2-E_2'),
```

$`E_1=(1-w)^k`$, $`E_2=(q-w)^k`$, and $`E_i'`$ is $`E_i`$ at $`w+u`$.

$`D(p)=M_n\ge M_m`$, so $`p(m,x)`$ also maximises for $`m`$ ordinary colours, and $`x`$ lies in the window of $`m`$ at $`\beta=1/m`$ (Section 4). If $`m\ge10^4`$, $`c\in[1.13,2.35]`$ by U1.

**Computation 6.**

* $`m=1`$: $`\hat D(x,1)<d_2`$ for all $`x`$, so $`m=1`$ is impossible when $`n\ge2`$.
* $`m=2,\dots,10100`$, one by one: $`Z>0`$ on the window.
* All $`m\ge10^4`$: $`Z\sqrt m\ge0.0044`$ for $`c\in[1.13,2.35]`$ (Section 7).

So $`m=n`$. Theorem 1 is proved. $`x<1`$ because $`B>0`$. The bound $`x>1/(n+1)`$: for $`n=1`$ name the heavier colour special; equal weights give $`D=0`$. For $`2\le n\le10100`$ the certified windows have $`x(n+1)\ge1.48`$. For $`n\ge10^4`$, $`c\ge1.13`$ gives $`x/q=c/\sqrt n>1/n`$, so $`x>1/(n+1)`$. For the corollary: if $`M_n=M_{n+1}`$, a maximiser for $`n`$ with one zero colour added would be a maximiser on $`n+2`$ colours with a colour of weight 0. ∎

## 7. Bounds for all small $`b`$ at once

Put $`\tau=kb`$. Let $`a=\alpha b`$, let the other large colour be $`\xi b`$, and let the rest have square sum $`\le b^2`$, $`0<b\le b_0`$. With $`g=1-(\alpha+\xi)b`$, $`q=1-\alpha b`$: the mean of $`w`$ is at most $`b\,\tau/g`$ for words without the other large colour and at most $`b(\xi+\tau/g)`$ for words with it, the masses satisfy $`g^k\ge e^{-(\alpha+\xi)\tau/g}`$ and $`q^k\ge e^{-\alpha\tau/q}`$, the share of words with the other colour is at least $`1-e^{-\xi\tau}`$, and

```math
g_k(w)\ge2\big[e^{-(k+1)w/(1-w)}-e^{-k(a+w)}\big],\qquad g_k(w)/a\ge2k(q-w)^k .
```

The bounds are monotone in $`b`$, so $`b_0`$ can be put in. The sum $`b\sum_kf(kb)`$ is compared with the integral of a step function below $`f`$. The loss is at most $`b_0`$ times the sum of the upward jumps, by summation by parts.

* **U1.** $`\hat D<d_{3000}`$ for $`\varepsilon\le0.0184`$, $`c\in[0.49,1.13]\cup[2.35,4]`$: the bounds above for $`b\le0.004`$, and direct boxes in $`(c,\varepsilon)`$ for larger $`\varepsilon`$.
* **U2.** $`|S|\ge2`$, $`b\le0.001`$, $`d=d_{2000}`$: the tests of Section 3, without the weight count.
* **U3.** (5.4). **U0.** The case $`m=1`$.
* **U4.** $`Z>0`$ for $`m\ge10^4`$. Put $`\epsilon=1/\sqrt m\le0.01`$, $`w=\epsilon\omega`$, $`u=q\epsilon^2`$, $`t=k\epsilon`$, $`\delta=(ku-w)/\epsilon\ge0`$. Then $`E\delta\le\epsilon qt^2/2`$ (the mean number of repeated colours is at most $`k^2/2m`$), $`E_1-E_1'\ge ku(1-w-u)^{k-1}`$ and $`E_2-E_2'\le ku(q-w)^{k-1}`$. So for any slope $`\lambda(t)\ge0`$, $`E\Phi_k/\epsilon^2\ge\min_\delta[\varphi(\delta)+\lambda\delta]-\lambda\epsilon qt^2/2`$, where $`\varphi`$ is the resulting explicit function. The limit is $`Z/\epsilon\to c\int_0^\infty te^{-ct-t^2}(ct-1+e^{-ct})\,dt>0`$.

## 8. The speed (Theorem 3)

Let $`\epsilon=n^{-1/2}`$, $`D_n(c)=X_0-Y_0`$ for $`p(n,x)`$ with $`x/q=c\epsilon`$, and

```math
R(c)=\int_0^\infty2c\Big[e^{-ct-t^2}\big(\tfrac12c^2t-c+ct^2-\tfrac12t\big)-e^{-2ct-t^2}\big(c^2t-\tfrac32c-\tfrac12t\big)\Big]dt .
```

**Lemma 5.** $`D_n(c)=l(c)-\epsilon R(c)+o(\epsilon)`$ uniformly for $`c`$ in a compact subset of $`(0,\infty)`$, where $`l(c)=\frac{c^2}{1+c^2}-2c\int_0^\infty(e^{-ct}-e^{-2ct})e^{-t^2}dt`$.

*Proof.* By (2.1), $`Y_0=c\epsilon\sum_kq^{k+1}E\,g_k(w)`$. Put $`t=k\epsilon`$. As $`0\le g_k\le2`$, the terms with $`t>\epsilon^{-1/8}`$ add at most $`2q^{k_0}`$, $`k_0\epsilon\ge\epsilon^{-1/8}`$, which is smaller than every power of $`\epsilon`$. Let $`t\le\epsilon^{-1/8}`$ and let $`r`$ be the number of repeats among the $`k`$ ordinary right shoes. So $`w=q\epsilon^2(k-r)`$. $`r`$ is stochastically at most $`\mathrm{Bin}(k,k/n)`$, and $`Er=k-n(1-(1-1/n)^k)=\frac{t^2}2+O(\epsilon(1+t)^3)`$. Then

```math
q^k=e^{-ct+\epsilon c^2t/2+O(\epsilon^2t)},\qquad(1-w)^k=\exp\big(-t^2+\epsilon[ct^2-\tfrac12t^3+tr]+\eta_1\big),
```

```math
(q-w)^k=\exp\big(-ct-t^2+\epsilon[\tfrac12c^2t-\tfrac12t^3+tr]+\eta_2\big),
```

with $`|\eta_i|\le C\epsilon^2(1+t)^4(1+r)`$. The exponential moments of $`\epsilon(1+t)r`$ are bounded in this range, because $`Ee^{\lambda r}\le\exp(t^2(e^\lambda-1))`$ and $`\epsilon t^3\to0`$. So we may take means and expand: $`r`$ is replaced by $`t^2/2`$ and cancels $`-t^3/2`$. With $`2-w=2(1-\frac12\epsilon t+\cdots)`$, $`1+q-w=2(1-\frac12\epsilon(c+t)+\cdots)`$ and the factor $`q=1-c\epsilon+\cdots`$, the $`k`$-th term is $`\epsilon[G(t)+\epsilon\,r_c(t)]+O(\epsilon^3(1+t)^{C}e^{-ct/2})`$, where $`G(t)=2c(e^{-ct}-e^{-2ct})e^{-t^2}`$ and $`r_c`$ is the integrand of $`R`$. Since $`G(0)=0`$, the sum over $`t=k\epsilon`$ differs from the integral by $`O(\epsilon^2)`$ for $`G`$, and by $`O(\epsilon)`$ for $`r_c`$. ∎

*Proof of Theorem 3.* $`M_n=\max_cD_n(c)`$ by Theorem 1. Outside $`[0.49,4]`$, $`D_n(c)\le0.1937`$ by (Far), which is less than $`l^*=\lim M_n`$. On $`[0.49,4]`$, $`l`$ has exactly one maximiser $`c^*`$: letting $`\varepsilon\to0`$ in U1 gives $`l\le0.194586<l^*`$ outside $`[1.13,2.35]`$, and $`l''<0`$ on $`[1.13,1.9]`$, $`l'<0`$ on $`[1.9,2.35]`$ ([const.py](checks-every-n/const.py), ball arithmetic). So the maximisers $`c_n`$ tend to $`c^*`$, and

```math
l^*-\epsilon R(c^*)+o(\epsilon)\le D_n(c^*)+o(\epsilon)\le M_n=l(c_n)-\epsilon R(c_n)+o(\epsilon)\le l^*-\epsilon R(c^*)+o(\epsilon).
```

$`\kappa'=R(c^*)=0.29012716563677834\ldots`$ with $`c^*=1.56223944091471\ldots`$ ∎

The formula for $`\kappa'`$ was on this page before, in [CONJECTURES.md](CONJECTURES.md), found by a heuristic expansion.

## 9. The computations

"First" programs use the interval class [iv.h](checks-every-n/iv.h) (rounding mode upward). The "second" program is [ref_cert.cpp](checks-every-n/second/ref_cert.cpp): another interval class (rounding to nearest, then one step outward), other formulas for $`D(p(n,x))`$ and $`\partial Y/\partial\log\varepsilon`$, other grids. It shares no code with the first, but it certifies the same inequalities, and one author wrote both. [myZ.cpp](audit-every-n-2/myZ.cpp) was written by the second referee.

| Claim | Region | First program | Second |
|---|---|---|---|
| 3 | $`2\le n\le200`$ | [certS](checks-every-n/certS.cpp) `0 .01 2 200 1` | `S 2 200` |
| 3 | $`n\ge200`$, $`b\ge0.005`$ | certS `-200 .005 0 0 1` | `S0 200 .005` |
| 3 | $`n\ge2000`$, $`b\ge0.001`$ | certS `-2000 .001 0 0 1` | `S0 2000 .001` |
| Lemma 4 | as stated | [certM](checks-every-n/certM.cpp) | `M` |
| Section 4 and 5a | $`2\le n\le3000`$ | [certC](checks-every-n/certC.cpp) | `L 2 3000` (5a for $`n\le1150`$, 5b above) |
| 5a, $`q+\sigma\le1`$ | $`16\le n\le60`$ | [cutcond](checks-every-n/cutcond.cpp) `16 60` (the first referee's program, with the interval class of the first programs) | `L`, which tests it on every box |
| 6 | $`2\le m\le10100`$ | [certZ](checks-every-n/certZ.cpp) | myZ `2 10100`; also `Z 2 3086` |
| 6, $`m=1`$ | all $`x`$ | [certU](checks-every-n/certU.cpp) U0 | `one` |
| U1–U4 | as stated | certU | `U` |
| Lemma D (Section 10) | $`\frac1{50}\le s\le1`$ | [certD.py](checks-every-n/certD.py) | [second_D.cpp](checks-every-n/second/second_D.cpp) |
| Section 8 | $`c\in[1.13,2.35]`$ | [const.py](checks-every-n/const.py) | mpmath, values only |

**How close Section 3 is.** For $`n\ge200`$, certS still passes with $`d=0.178`$ in place of $`0.18034`$ and fails with $`d=0.175`$ (second referee). So there is room of at least 0.002 in $`D`$. The second program needed a finer grid for the rows `S0`: it works on fixed slices of $`b`$ with a constant ratio, and passes both rows with ratio 1.01.

**Changed after the second report, then read by a third AI referee.** No inequality of the proof was changed. The referee found the changes correct. Rerun in full: modes `U` and `one`, and second_D. Rerun on samples: `S`, `S0`, `M`, `L`, `Z`. certD.py ran in full, but with another interval library in place of python-flint. const.py was not rerun. After this third report we added only checks of arguments, ranges and counts, and changed one message.

* *Second program, mode* `S`: the referee's repair, which starts $`b`$ low enough for small $`n`$.
* *Second program, thresholds* (modes `S`, `S0`): the bound for $`Y_a`$ now holds on the whole range of the other weight $`x`$. It used one end of the range without a reason. The same gap was in the threshold part of mode `U`, which the referee did not mention; we closed it too.
* *Second program, mode* `Z`: it refuses $`m>3086`$, where Lemma 4 is not certified for its blocks.
* *First programs:* argument checks, a count of the cases done, an error code on failure, and corrected comments. The tested inequalities are the same.
* *certD.py:* the radius of a box now allows for the rounding of its centre.

After these changes we ran again: every first program over its full range, except certZ; and the second program in every mode except `L`, whose logic did not change. All passed, with the same printed values of $`d_n`$ and $`\theta`$ as before. The numbers of boxes in modes `S0` and `U` rose a little, because the thresholds are now more careful, and those in mode `S` rose for small $`n`$, because it now starts at a smaller $`b`$. For certZ, whose tested inequality did not change, and for `L` we ran samples ($`m\le3000`$ for certZ), and they agree with the stored outputs. The stored files for these two are the older ones.

**To rerun.** `bash verify.sh` does a part, `bash verify.sh full` all of it except certZ for most $`m`$ (myZ covers them) and the modes `S0`, `L` and `Z` of the second program. First programs: `g++ -std=c++17 -O2 -frounding-math -ffp-contract=off` (certC `r 3000 4` for $`r=2,3,4,5`$; certM `.1 1 .26 6.8` and `.018 .1 .45 4.5`; certZ `m1 m2 step`). For ref_cert, second_D and myZ leave out `-frounding-math`. The Python programs need numpy, scipy, mpmath and python-flint. The stored outputs are in [results](checks-every-n/results); two long ones are packed with `xz`.

**Checks from the definition.** [check_def.py](checks-every-n/second/check_def.py) computes $`Y`$ exactly from the definition (a Markov chain on the sets of colours seen on each side) and compares it with (2.1), (Merge), Blanking, (3.1), the threshold, the bound in 5a and the formula for $`Z`$, on random unequal weights. [check_large.py](checks-every-n/second/check_large.py) does the same for Section 7, (5.3), (5.4) and $`Z`$ at larger $`n`$. [search.py](checks-every-n/second/search.py) looks for counterexamples to Theorem 1 directly. These checks are in floating point and are evidence, not proof.

## 10. The second question (Theorem 4)

Here $`0<x<1`$, $`q=1-x`$, $`0<\beta\le1`$, $`b=1-\beta`$, $`\varepsilon=\sqrt\beta`$, $`c>0`$ with $`x/q=c\varepsilon`$, and $`s:=x/q`$, so $`q=1/(1+s)`$. In an endless row of draws each shoe is *special* with chance $`x`$, otherwise *ordinary*, independently. $`U`$ is the first draw at which both sides have had a special shoe. $`M`$ and $`M'`$ are the numbers of ordinary left and right shoes before $`U`$. $`Y(x,\beta)=E\,b^{MM'}`$ (with $`b^0=1`$) for alternating draws; this is the function in (One). Also

```math
\tilde Y(c)=E\,e^{-T^2}=\int_0^\infty2c(e^{-ct}-e^{-2ct})e^{-t^2}dt,\qquad T=\max(T_1,T_2),\ T_i\text{ independent exponential with rate }c .
```

**Theorem 4.** $`Y(x,\beta)>\tilde Y(c)`$ for all $`c>0`$, $`0<\beta\le1`$.

*Consequence.* $`c^2/(1+c^2)-Y(x,\beta)<c^2/(1+c^2)-\tilde Y(c)=l(c)\le l^*`$. This is (B2) of [proof.md](proof.md). So it is a second, independent route to Conjecture 5, which does not use the two-variable computations of Lemmas S5 and S6 there. A smaller computation, in the one variable $`s`$, remains (10d).

### 10a. $`s\ge1`$: alternating draws are the best order

For any order of left and right draws let $`Y(\text{order})=E\,b^{MM'}`$. View an order as a lattice path: $`(i,j)`$ means that $`i`$ left and $`j`$ right shoes have been drawn. If the next draw is a left one and is $`U`$, the $`i`$ left shoes are ordinary and among the $`j`$ right ones there is a special one. Each ordinary right shoe gives a factor $`b^i`$. So this step contributes

```math
xq^i\big[(x+qb^i)^j-(qb^i)^j\big]=xq^{i+j}g(i,j),\qquad g(i,j)=(s+b^i)^j-b^{ij},
```

and a right step from $`(i,j)`$ contributes $`xq^{i+j}g(j,i)`$. As $`1-q(s+B)=q(1-B)`$ and $`1-qB=x+q(1-B)`$,

```math
g(i,j)-q\,g(i,j+1)=q\,G(i,j)-x\,b^{ij},\qquad G(i,j)=(1-b^i)\big[(s+b^i)^j-b^{ij}\big].
```

So replacing "left, right" by "right, left" at $`(i,j)`$ changes $`Y`$ by $`xq^{i+j+1}\Delta(i,j)`$, $`\Delta(i,j)=G(j,i)-G(i,j)`$.

**Lemma A.** If $`s\ge1`$ and $`i>j\ge0`$ then $`\Delta(i,j)\ge0`$.

*Proof.* For $`j=0`$ both terms are 0. Let $`j\ge1`$, $`r=i/j>1`$, $`z=b^j`$, $`y=b^i=z^r`$. Then $`z^i=y^j=b^{ij}`$, and with $`a=(s+z)^r`$, $`e=s+y`$ the claim is $`(1-z)(a^j-y^j)\ge(1-y)(e^j-y^j)`$. First, $`a\ge s^r+z^r\ge e`$. If $`z=0`$ the claim is $`a^j\ge e^j`$. If $`z=1`$ both sides are 0. Let $`0<z<1`$. For $`a\ge e>y>0`$ the ratio $`(a^j-y^j)/(e^j-y^j)`$ does not decrease in $`j`$: $`\frac{d}{dj}\ln(a^j-y^j)=\ln y+\tau/(1-e^{-j\tau})`$ with $`\tau=\ln(a/y)`$, which increases in $`\tau`$. So it is enough to take $`j=1`$, that is

```math
(1-z)\,\frac{(s+z)^r-z^r}{s}\ \ge\ 1-z^r .
```

The left side does not decrease in $`s`$ (slope of a chord of the convex function $`t^r`$), so $`s=1`$ is enough: $`f(r):=(1+z)^r(1-z)+z^{r+1}\ge1`$. Now $`f(1)=1`$, $`f`$ is convex in $`r`$, and

```math
f'(1)=(1-z^2)\ln(1+z)+z^2\ln z\ \ge\ (1-z^2)\frac z2-z^2\,\frac{1-z^2}{2z}=0,
```

because $`\ln(1+z)\ge z/2`$ and $`-\ln z\le(1/z-z)/2`$ on $`(0,1]`$. ∎

**Lemma B.** If $`s\ge1`$, alternating draws have the largest $`Y`$ among all orders with infinitely many draws on each side.

*Proof.* Let $`\sigma`$ be such an order. Follow it until it leaves the square $`[0,n]^2`$, then go along the side of the square to $`(n,n)`$, then alternate. This order $`\sigma_n`$ agrees with $`\sigma`$ in the first $`n`$ draws, so $`|Y(\sigma_n)-Y(\sigma)|`$ is at most the chance that $`U`$ comes after draw $`n`$ of $`\sigma`$, which tends to 0. In $`\sigma_n`$, up to $`(n,n)`$, let $`d=\max|i-j|`$. If $`d\ge2`$, take a point with $`|i-j|=d`$, say $`i-j=d`$. It is entered by a left step from $`(i-1,j)`$ and left by a right step. Swapping these two steps adds $`xq^{i+j}\Delta(i-1,j)\ge0`$, as $`i-1>j`$. The case $`j-i=d`$ is the mirror image. After finitely many swaps $`d\le1`$. Then the path passes through all $`(k,k)`$, and at each of them the two orders give the same, since $`\Delta(k,k)=0`$. So $`Y(\sigma_n)\le Y(\text{alternating})`$. ∎

*Proof of Theorem 4 for $`s\ge1`$.* Let the side of each draw be decided by a fair coin. Almost every order has infinitely many draws on each side, so by Lemma B $`Y(x,\beta)\ge Y_{coin}`$, the mean over the orders. Put the draws at the times of a Poisson process such that on each side, independently, special shoes come at rate $`c`$ and ordinary ones at rate $`1/\varepsilon`$ (the ratio is $`c\varepsilon=s`$). The first special shoes come at times $`T_1,T_2`$, and given these, the ordinary shoes up to time $`T`$ on the two sides are independent Poisson numbers $`N,N'`$ with mean $`T/\varepsilon`$. As $`1-b^N\le\beta N`$ and by Jensen,

```math
Y_{coin}=E\,b^{NN'}=E\,e^{-(T/\varepsilon)(1-b^N)}\ge E\,e^{-(T/\varepsilon)\beta N}\ge E\,e^{-(T/\varepsilon)\beta\,T/\varepsilon}=E\,e^{-T^2}=\tilde Y(c).
```

The first inequality is strict, because $`1-b^N<\beta N`$ for $`N\ge2`$. ∎

(The last display holds for every $`s`$. Lemma A is false for $`s<1`$, and for $`c`$ below about $`\varepsilon`$ alternating draws are numerically worse than the coin. So $`s<1`$ needs another argument.)

### 10b. $`s\le1`$: removing $`\beta`$

Let $`\varphi(a)=(1-e^{-s\sqrt a})^2`$, $`a\ge0`$. It increases, and with $`t=\sqrt a`$, $`\varphi'(a)=s\,e^{-st}\,(1-e^{-st})/t`$ decreases. So $`\varphi`$ is concave. Let $`E_1`$ be exponential with mean 1 and $`A=E_1/\beta`$. Then

```math
\tilde Y(c)=P(E_1>T^2)=E\,(1-e^{-c\sqrt{E_1}})^2=E\,\varphi(A).
```

Let $`J\ge0`$ be independent of the draws with $`P(J\ge j)=b^j`$. Then $`Y(x,\beta)=P(J\ge MM')=E\,Q_J`$ with $`Q_j=P(MM'\le j)`$. $`J+1`$ and $`A`$ both have mean $`1/\beta`$, and for integers $`j\ge0`$ and $`0\le t\le1`$

```math
E(J+1-j-t)^+=\frac{b^j(1-\beta t)}\beta\le\frac{e^{-\beta(j+t)}}\beta=E(A-j-t)^+ .
```

So $`J+1`$ is below $`A`$ in the convex order, and $`E\,\varphi(A)\le E\,\varphi(J+1)`$. With

```math
\mathcal D(N):=\sum_{j<N}Q_j-S(N)=E(N-MM')^+-S(N),\qquad S(N)=\sum_{i=1}^N\varphi(i),
```

summation by parts gives $`Y(x,\beta)-\tilde Y(c)\ge\sum_{j\ge0}\beta b^j(Q_j-\varphi(j+1))=\beta^2\sum_{N\ge1}b^{N-1}\mathcal D(N)`$. So Theorem 4 for $`s\le1`$ follows from the next lemma, which has only one parameter.

**Lemma D.** For $`0<s\le1`$ and every integer $`N\ge1`$, $`\mathcal D(N)>0`$.

### 10c. Tools for Lemma D

*Groups.* Let $`l,l'`$ be the numbers of ordinary shoes before the first special one on each side and $`k=\max(l,l')`$. If $`l\le l'=k`$ then $`MM'=k(l+\mathrm{Bin}(k-l,q))`$; if $`l'<l=k`$ then $`MM'=k(l'+\mathrm{Bin}(k-1-l',q))`$ ([proof.md](proof.md), Lemma S4). With $`P_k=P(\max(l,l')=k)`$ and $`W_k=E[MM';\max(l,l')=k]`$, summing over the smaller one gives

```math
F_K:=\sum_{k\le K}P_k=(1-q^{K+1})^2,\qquad W_k=xq^kk\big[(k+1)q(1-q^k)+k(q-q^k)\big].
```

With $`C_K=\sum_{k\le K}W_k`$, for every $`K`$

```math
E(N-MM')^+\ \ge\ N F_K-C_K.\qquad\text{(10.1)}
```

*Concavity.* For fixed $`K`$, $`N\mapsto NF_K-C_K-S(N)`$ is concave on the integers, as $`\varphi`$ increases. So if it is positive at two values of $`N`$, it is positive between them.

*Blocks.* By concavity of $`\varphi`$, $`\sum_{i=M(M-1)+1}^{M(M+1)}\varphi(i)\le2M\,\varphi(M^2+\tfrac12)`$.

*Tail.* Summing the $`W_k`$ gives $`s^2E[MM']=3-\frac{1+s}{2+s}+\frac1{1+s}`$. As $`1-\varphi`$ is convex, the trapezoidal rule gives $`\sum_{i\ge1}(1-\varphi(i))\ge\int_0^\infty(1-\varphi)-\frac12=\frac7{2s^2}-\frac12`$. So

```math
\mathcal D(\infty)=\sum_{i\ge1}(1-\varphi(i))-E[MM']\ge\frac{\mathcal T(s)}{s^2},\qquad\mathcal T(s)=\frac12+\frac{1+s}{2+s}-\frac1{1+s}-\frac{s^2}2 .
```

And $`\mathcal D(\infty)-\mathcal D(N)\le\sum_{i>N}(1-\varphi(i))<\int_N^\infty2e^{-s\sqrt a}da=4e^{-t}(1+t)/s^2`$, $`t=s\sqrt N`$. So

```math
\mathcal D(N)>0\quad\text{whenever}\quad4e^{-t}(1+t)\le\mathcal T(s),\ t=s\sqrt N.\qquad\text{(10.2)}
```

### 10d. $`\frac1{50}\le s\le1`$ (computation in one variable)

For $`\frac3{10}\le s\le1`$ the program shows for each $`N`$ not covered by (10.2) (at most 232 of them) that $`NF_K-C_K-S(N)>0`$ for some $`K`$. For $`\frac1{50}\le s\le\frac3{10}`$ it uses concavity: it shows positivity at $`(N,K)=(1,1),(2,1),(3,1),(3,2),(6,2)`$, and for each $`3\le M\le364`$ (fewer for larger $`s`$) at $`N=M(M-1)`$ and $`N=M(M+1)`$ with $`K=M`$, with $`S`$ bounded by blocks from $`S(6)`$ on. [certD.py](checks-every-n/certD.py) does this with 35 + 67 boxes in $`s`$ (ball arithmetic, mean value form). [second_D.cpp](checks-every-n/second/second_D.cpp) does it with 192 + 5251 boxes (own interval class, no derivatives, $`P_k`$ and $`W_k`$ summed term by term).

### 10e. $`0<s\le\frac1{50}`$ (by hand)

Write $`\lambda=\ln(1+s)`$, so $`q=e^{-\lambda}`$, $`s-s^2/2\le\lambda\le s`$, $`x=sq\le\lambda`$ and $`0.98<q<1`$.

**$`N\le6`$.** $`\varphi(i)\le s^2i`$, so $`S(1),S(2),S(3),S(6)\le s^2,3s^2,6s^2,21s^2`$, and $`s^2=x^2(1+s)^2\le1.0404\,x^2`$. We have $`F_1=x^2(1+q)^2`$, $`F_2=x^2(1+q+q^2)^2`$, $`C_1=2x^2q^2`$, $`C_2=2x^2q^2+2x^2q^3(5+3q)\le18x^2`$. In units of $`x^2`$:

* $`(1,1)`$: $`(1+q)^2-2q^2=2-x^2>1.0404`$. $`(2,1)`$: $`2(1+q)^2-2q^2=2+4q>3.13`$.
* $`(3,1)`$: $`3(1+q)^2-2q^2>11.7-2>6.25`$. $`(3,2)`$: $`3(1+q+q^2)^2-18>7.8>6.25`$. $`(6,2)`$: $`6(1+q+q^2)^2-18>33>21.9`$.
* $`(6,3)`$: $`W_3=3x^2q^4(7+7q+4q^2)`$, and $`6(1+q+q^2+q^3)^2`$ minus $`C_3/x^2`$ is $`6+12q+16q^2+14q^3-9q^4-9q^5-6q^6\ge24q^3`$. And $`24q^3x^2=24q^5s^2>21s^2`$, as $`(1.02)^5<1.105<24/21`$.

By concavity $`\mathcal D(N)>0`$ for $`N\le6`$.

**$`N\ge6`$.** For $`M\ge3`$ let $`b_M`$ and $`a_M`$ be the values of $`NF_M-C_M-S^*(N)`$ at $`N=M(M-1)`$ and $`N=M(M+1)`$, where $`S^*\ge S`$ is $`S(6)`$ plus the block bounds. We need $`a_M,b_M>0`$ for $`3\le M\le M_1-1`$, $`M_1=\lfloor1/(5s^2)\rfloor`$. This covers all $`N\le(M_1-1)M_1`$. For larger $`N`$, $`t=s\sqrt N\ge s(M_1-1)\ge\frac1{5s}-2s\ge\frac1{6s}=:t_0\ge\frac{50}6`$, and (10.2) holds: $`\mathcal T(s)=\frac s{2(2+s)}+\frac s{1+s}-\frac{s^2}2\ge s=\frac1{6t_0}`$, while $`24t_0(1+t_0)e^{-t_0}<1`$ for $`t_0\ge8.3`$.

*Increments of $`b_M`$.* $`b_3>0`$ is the case $`(6,3)`$. Let $`M\ge4`$, $`u=q^M`$, $`\tau=sM\le\frac1{5s}`$, $`v=\exp(-s\sqrt{(M-1)^2+\frac12})`$. From the definitions

```math
b_M-b_{M-1}=2(M-1)\big[(1-u)^2-(1-v)^2\big]-e_M,\qquad e_M=W_M-M(M-1)P_M=xuM\big[3(1-u)-x(1-2u)-2Mx\big].
```

Write $`v=ue^\delta`$. As $`\sqrt{(M-1)^2+\frac12}\le M-1+\frac1{4(M-1)}`$, $`\delta\ge\delta_0:=s-\frac s{4(M-1)}-\frac{s\tau}2`$. The bracket is $`(v-u)(2-u-v)=u(e^\delta-1)(2-u-ue^\delta)`$, which increases in $`\delta`$ while $`v<1`$. So it is at least $`u[2(1-u)(e^{\delta_0}-1)-u(e^{\delta_0}-1)^2]`$. Here $`e^{\delta_0}-1\ge\delta_0`$ and, as $`|\delta_0|\le s\max(1,\tau/2)`$ and $`\delta_0\le0.02`$, $`(e^{\delta_0}-1)^2\le1.03\,s^2\max(1,\tau^2/4)`$. Also $`xM\le\tau`$, $`x^2M\le s\tau`$, and $`2M^2x^2\ge2M^2s^2(1-2s)=s(2M\tau-4\tau^2)`$. Adding up,

```math
\frac{b_M-b_{M-1}}{us}\ \ge\ (1-u)(M-5+2\tau)+u\tau\big(2M-1-2.06\max(1,\tfrac{\tau^2}4)\big)-4\tau^2 .\qquad\text{(10.3)}
```

This is positive:

* $`\tau\le1`$, $`M=4`$: $`\tau\le0.08`$, $`1-u\le\tau`$, $`u\ge0.92`$, so it is at least $`\tau(-1+4.5-0.32)`$.
* $`\tau\le1`$, $`M\ge5`$: the first term is $`\ge0`$, $`u\ge e^{-1}`$, $`2M-3.06\ge1.38M`$, so it is at least $`\tau M(0.5-4s)`$.
* $`\tau\ge1`$: $`M\ge50`$ and $`M=\tau/s\ge5\tau^2`$, so the second term is $`\ge0`$. $`M-5\ge0.9M`$, $`1-u\ge1-e^{-0.99\tau}`$ and $`4\tau^2=4\tau s\,M`$. So it is at least $`M[0.9(1-e^{-0.99\tau})-4\tau s]`$. The bracket is at least $`0.56-0.16`$ for $`1\le\tau\le2`$, at least $`0.77-0.4`$ for $`2\le\tau\le5`$, and at least $`0.89-0.8`$ for $`5\le\tau\le\frac1{5s}`$.

So $`b_M`$ increases for $`3\le M\le M_1`$ and is positive.

*The values $`a_M`$, $`3\le M\le M_1-1`$.* First, $`a_M-b_M=2M[(1-u')^2-(1-v')^2]`$ with $`u'=q^{M+1}`$, $`v'=\exp(-s\sqrt{M^2+\frac12})`$. This is $`\ge0`$ if $`s(M+\frac1{4M})\le(s-\frac{s^2}2)(M+1)`$, that is if $`s(M+1)\le2-\frac1{2M}`$, so certainly if $`s(M+1)\le\frac{11}6`$. Second, let $`s(M+1)>\frac{11}6`$. Then $`a_M=b_{M+1}+e_{M+1}`$. With $`m=M+1`$ and $`u=q^m`$ we have $`3(1-u)>x`$ and $`x\le\lambda`$, so $`e_m\ge-2x^2m^2u\ge-2(\lambda m)^2e^{-\lambda m}\ge-8e^{-2}>-1.09`$. And $`b_m`$ is at least the sum of the increments over the integers $`M'`$ with $`1\le sM'\le\frac{11}6`$. There are at least $`\frac5{6s}-1\ge40`$ of them, and by the third case above (the bracket is at least $`0.56-0.15`$) each is at least $`usM'\cdot0.4\ge0.4\,\tau e^{-\tau}\ge0.4\cdot\frac{11}6e^{-11/6}>0.11`$. So $`b_m>4.4`$ and $`a_M>0`$. ∎

This proves Lemma D and Theorem 4.

**Checks.** [check_Q2.py](checks-every-n/second/check_Q2.py) computes $`Y`$ for every balanced order of up to 8 draws from the definition (exact fractions) and confirms Lemma B, tests Lemma A in exact fractions, builds the law of $`MM'`$ from the two cases and compares it with $`F_K`$, $`W_k`$, $`E[MM']`$, (10.1) and Lemma D, and compares $`Y`$ with $`\tilde Y`$ on a grid ($`0.02\le\varepsilon\le1`$, $`0.02\le c\le60`$). [check_hand.py](checks-every-n/second/check_hand.py) tests every inequality of 10e numerically. These are floating point or small cases: evidence, not proof.

## 11. Credits

Arratia and DeSalvo: the problem, $`p(n,x)`$, the conjecture for socks, and the remark that they have no evidence for its analogue for shoes. [proof.md](proof.md): (Merge), (One), (Far), $`l^*`$, the formula for $`\kappa'`$. Sidorenko's inequality for complete bipartite graphs enters through (One). Negative association of occupancy indicators: Joag-Dev and Proschan ([1983](https://doi.org/10.1214/aos/1176346079)), Dubhashi and Ranjan ([1998](https://doi.org/10.1002/%28sici%291098-2418%28199809%2913:2%3C99::aid-rsa1%3E3.0.co;2-m)). The two AI referees contributed the corrections and programs named above. The Poisson clocks in 10a are the usual device from the coin case in [proof.md](proof.md); geometric below exponential in the convex order is standard.

## 12. Remarks by the second referee

Three shortcuts. We have not adopted them.

* The condition $`q+\sigma\le1`$ in 5a can be dropped if the tail bound gets the factor $`\max(1,q+\sigma)^3`$.
* Section 5a can stop at $`n=1150`$, because Lemma L already works from there with the window of Section 4 (ratio at most 0.88).
* Section 6 can be done without Lemma 4 and U1, by blocks of $`m`$ with the smallest $`x`$ taken at the largest $`m`$ of the block. This is what myZ.cpp does.
