# Proofs of the five conjectures

**Status.** Written by an AI agent (Claude) and read by one fresh AI referee (Claude, [report](audit-opus/AUDIT.md)), who found one gap in an extra (B5) and none in the proofs of the conjectures. Theorem A7 and the replacement for Lemma 1 in B5 were written by the referee. A second AI referee (also Claude) then rederived every step of this file, these two parts included, and found no error. No human has read any of this, and nothing is in Lean.

Part A (socks: Conjectures 1, 2, 3) is a proof on paper with no computation, apart from the decimals of the constant. Part B (shoes: Conjectures 4, 5) is a proof on paper plus two certified computations (Lemmas S5 and S6). "The paper" is Arratia and DeSalvo, [arXiv:1211.6486v2](https://arxiv.org/abs/1211.6486v2). Numbers of equations refer to that version.

## Notation

$`p`$ is a probability distribution on a finite or countable set of colours, $`s_2=\sum p_i^2`$ and $`X_i=p_i^2/s_2`$. $`Y`$ is the colour of the first match. $`D(p)=d_{TV}(X,Y)=\sup_S[X(S)-Y(S)]`$. If $`D(p)>0`$, the supremum is reached at $`S=\{i:X_i>Y_i\}`$. For a set $`S`$ of colours write

```math
A=\sum_{i\in S}p_i^2,\qquad B=\sum_{i\notin S}p_i^2,\qquad c=\sqrt{A/B},\qquad\text{so}\quad X(S)=\frac{A}{A+B}=\frac{c^2}{1+c^2}.
```

If $`D(p)>0`$, then for that $`S`$ both $`A>0`$ and $`B>0`$ (if $`B=0`$ then $`X(S)=Y(S)=1`$). Colours of weight 0 are allowed.

# Part A. Socks

Draw at the times of a rate-1 Poisson process. The arrival processes of the colours are independent with rates $`p_i`$, and $`T_i`$, the time of the second sock of colour $`i`$, has $`P(T_i>t)=(1+p_it)e^{-p_it}`$. $`Y`$ is the colour with the smallest $`T_i`$. (This is the paper's own set-up in the proof of its Theorem 2.) Put $`T_S=\min_{i\in S}T_i`$ and $`V=\min_{i\notin S}T_i`$. They are independent and $`Y(S)=P(T_S<V)`$. Multiplying all rates by one constant does not change $`P(T_S<V)`$.

**Lemma A1.** For fixed $`t>0`$ let $`h_t(v)=\ln(1+t\sqrt v)-t\sqrt v`$, $`v\ge0`$. Then $`h_t(0)=0`$, $`h_t`$ is strictly convex, and $`h_t(v)>-t^2v/2`$ for $`v>0`$.

*Proof.* With $`u=t\sqrt v`$,

```math
h_t'(v)=\frac{-u}{1+u}\cdot\frac{t^2}{2u}=-\frac{t^2}{2(1+u)},
```

which is strictly increasing in $`v`$ and is greater than $`-t^2/2`$ for $`v>0`$. ∎

Note $`\ln P(T_i>t)=h_t(p_i^2)`$.

**Lemma A2.** For $`t>0`$:

* (i) $`P(T_S>t)\le(1+at)e^{-at}`$ with $`a=\sqrt A`$, with equality only if $`S`$ has one colour of positive weight;
* (ii) if the complement of $`S`$ has at most $`n`$ colours, $`P(V>t)\ge[(1+bt)e^{-bt}]^n`$ with $`b=\sqrt{B/n}`$, with equality only if the complement has exactly $`n`$ colours, all of weight $`b`$;
* (iii) in all cases $`P(V>t)>e^{-Bt^2/2}`$.

*Proof.* (i) A convex function with $`h(0)=0`$ is superadditive on $`[0,\infty)`$, strictly if it is strictly convex and two arguments are positive, so $`\sum_Sh_t(p_i^2)\le h_t(A)`$ (countable sums by limits). (ii) Pad with zero weights to $`n`$ colours. Jensen gives $`\sum h_t(p_j^2)\ge n\,h_t(B/n)`$. (iii) Sum $`h_t(v)>-t^2v/2`$. ∎

For $`n\ge1`$ and $`c>0`$ let $`p(n,x)`$ be the paper's distribution with $`x=c/(c+\sqrt n)`$, so that $`x/((1-x)/\sqrt n)=c`$, and let

```math
f_n(c)=X(0)-Y(0)\ \text{for}\ p(n,x)\;=\;\frac{c^2}{1+c^2}-\int_0^\infty c^2te^{-ct}H_n(t)\,dt,\qquad H_n(t)=\left[\left(1+\frac t{\sqrt n}\right)e^{-t/\sqrt n}\right]^n,
```

```math
l(c)=\frac{c^2}{1+c^2}-\int_0^\infty c^2te^{-ct}e^{-t^2/2}\,dt\qquad\text{(the paper's (20))}.
```

(The formula for $`f_n`$ is the race above with rates rescaled so that the ordinary colours have rate $`1/\sqrt n`$. Colour 0 is the special colour.)

**Theorem A3.** Let $`A>0`$ and $`B>0`$. If the complement of $`S`$ has at most $`n`$ colours then $`X(S)-Y(S)\le f_n(c)`$. With no restriction on the number of colours, $`X(S)-Y(S)<l(c)`$.

*Proof.* $`T_S`$ and $`V`$ are independent. By Lemma A2, $`T_S`$ is stochastically at most a variable $`T'`$ with density $`a^2te^{-at}`$, and $`V`$ is stochastically at least $`V'`$ with $`P(V'>t)=[(1+bt)e^{-bt}]^n`$ (respectively $`e^{-Bt^2/2}`$). So $`Y(S)=P(T_S<V)\ge P(T'<V')`$ for independent $`T',V'`$. Rescale time by $`\sqrt B`$: $`T'`$ gets rate $`a/\sqrt B=c`$, and the survival function of $`V'`$ becomes $`H_n`$ (respectively $`e^{-t^2/2}`$). The value of $`X(S)`$ is the same on both sides, $`c^2/(1+c^2)`$. Strictness in the second case comes from (iii). ∎

**Theorem A4 (Conjecture 2, every $`n`$).** Among all distributions on $`n+1`$ colours, $`D`$ is maximised by some $`p(n,x_n)`$.

*Proof.* $`n=0`$ is trivial. Let $`n\ge1`$, $`D(p)>0`$ and $`S=\{X_i>Y_i\}`$. $`S`$ is not empty, so its complement has at most $`n`$ colours, and $`D(p)=X(S)-Y(S)\le f_n(c)=X(0)-Y(0)`$ computed for $`p(n,x)`$, $`x=c/(c+\sqrt n)`$. Hence $`D(p)\le D(p(n,x))`$. Here $`x>1/(n+1)`$: otherwise the special colour is a least likely one, the paper's Lemma 1 gives $`X(0)\le Y(0)`$, and $`D(p)\le0`$. (Directly: $`Y_i/p_i^2=\int_0^\infty\frac t{1+p_it}\prod_j(1+p_jt)e^{-p_jt}\,dt`$ strictly decreases in $`p_i`$. This also gives $`f_n(c)>0`$ for $`c>1/\sqrt n`$.) Finally $`f_n`$ is continuous, $`f_n(c)\to0`$ as $`c\to0`$ or $`\infty`$, and $`f_n>0`$ for $`c>1/\sqrt n`$ (paper, Section 6), so a maximiser exists. ∎

**Theorem A5 (Conjecture 1 with the sharp constant).** $`\sup_pD(p)=l_0:=\max_cl(c)=0.18320006240871060603982\ldots`$, over finite and countable colour sets, and $`D(p)<l_0`$ for every $`p`$.

*Proof.* $`D(p)<l(c)\le l_0`$ by Theorem A3. Conversely $`D(p(n,x))=f_n(c)`$ for $`c>1/\sqrt n`$, and $`f_n(c)\to l(c)`$: $`H_n(t)\to e^{-t^2/2}`$ pointwise and $`0\le H_n\le1`$, so dominated convergence applies. The digits are from [constants.py](checks/constants.py). ∎

**Theorem A6 (Conjecture 3, every $`n`$).** For $`n\ge1`$ the function $`f_n`$ has exactly one maximiser on $`(0,\infty)`$, and up to relabelling $`p(n,x_n)`$ is the only distribution on $`n+1`$ colours that maximises $`D`$. Likewise $`l`$ has exactly one maximiser.

*Proof.* Put $`\nu=1/\sqrt n`$, and $`\nu=0`$ for $`l`$ (then $`H=e^{-t^2/2}`$).

**Step 1.** $`-H'(t)=tH(t)/(1+\nu t)`$. Write $`\int c^2te^{-ct}H(t)\,dt=\int ue^{-u}H(u/c)\,du`$ and differentiate:

```math
f'(c)=c\left[\frac2{(1+c^2)^2}-M(c)\right],\qquad M(c)=\int_0^\infty t^3e^{-ct}e^{-V(t)}\,dt,\qquad e^{-V}=\frac H{1+\nu t}.
```

For $`\nu>0`$, $`V(t)=t/\nu-(1/\nu^2-1)\ln(1+\nu t)`$, so $`V(0)=0`$, $`V'=(t+\nu)/(1+\nu t)`$ and $`V''=(1-\nu^2)/(1+\nu t)^2\ge0`$. For $`\nu=0`$, $`V=t^2/2`$. Let $`r=M/2`$ and $`g(c)=r(c)^{-1/2}-1-c^2`$. Then $`f'(c)`$ has the sign of $`g(c)`$.

**Step 2: $`g`$ is strictly concave.** Let $`\mu`$ and $`\mathrm{Var}`$ be the mean and variance of the density $`w`$ proportional to $`t^3e^{-ct-V}`$. Since $`r'/r=-\mu`$ and $`r''/r=\mathrm{Var}+\mu^2`$,

```math
(r^{-1/2})''=r^{-1/2}\left(\tfrac34\mu^2-\tfrac12(\mathrm{Var}+\mu^2)\right)=r^{-1/2}\left(\tfrac14\mu^2-\tfrac12\mathrm{Var}\right).
```

(a) $`\mathrm{Var}\ge\mu^2/8`$. Let $`\sigma=(tw)'/w=4-ct-tV'`$. Integrating by parts, $`E\sigma=0`$ and $`E[t\sigma]=-\mu`$, so $`\mu^2=\mathrm{Cov}(t,\sigma)^2\le\mathrm{Var}\cdot E\sigma^2`$, and

```math
E\sigma^2=\int\sigma\,(tw)'\,dt=-E[t\sigma']=E[ct+tV'+t^2V''].
```

$`E\sigma=0`$ says $`E[ct+tV']=4`$. Also $`t^2V''\le tV'`$, because $`t(1-\nu^2)\le(t+\nu)(1+\nu t)`$. So $`E\sigma^2\le8`$.

(b) $`\mu^2\le16(M/6)^{1/2}`$. Let $`\psi=e^{-ct-V}`$, log-concave with $`\psi(0)=1`$, and choose $`\lambda>0`$ with $`\int t^3\psi=6/\lambda^4`$. The function $`V(t)+ct-\lambda t`$ is convex and 0 at $`t=0`$, so $`\psi-e^{-\lambda t}`$ is first $`\ge0`$ and then $`\le0`$, changing sign at some $`t_0`$ (or vanishes identically). Hence $`\int t^4(\psi-e^{-\lambda t})\le t_0\int t^3(\psi-e^{-\lambda t})=0`$, that is $`\int t^4\psi\le24/\lambda^5`$, and

```math
\mu\le\frac{24/\lambda^5}{6/\lambda^4}=\frac4\lambda=4\left(\frac M6\right)^{1/4}.
```

Together

```math
(r^{-1/2})''\le\tfrac3{16}\mu^2r^{-1/2}\le3\left(\frac M6\right)^{1/2}\left(\frac M2\right)^{-1/2}=\sqrt3<2,
```

so $`g''<0`$.

**Step 3.** $`H(t)\ge e^{-t^2/2}`$ gives $`M(0)=\int t^2(-H')=2\int tH\ge2`$, so $`g(0)\le0`$. A strictly concave function with $`g(0)\le0`$ is positive on $`(0,\infty)`$ exactly on one open interval (possibly empty). So $`f`$ decreases, then increases, then decreases, where the first or last piece may be missing. Since $`f(0+)=0`$, $`f(\infty)=0`$ and $`f`$ is positive somewhere, the maximum is reached exactly once, at the right end of the interval. ($`l`$ is positive at $`c=1.5`$, and $`f_n`$ is positive for $`c>1/\sqrt n`$.)

**Step 4.** If $`D(p)=\max f_n`$ on $`n+1`$ colours, then equality holds in Theorem A3, so $`P(T_S>t)`$ and $`P(V>t)`$ equal their bounds for all $`t>0`$ (both are continuous, and $`T'`$ and $`V'`$ have positive densities on $`(0,\infty)`$). By Lemma A2, $`S`$ has one colour of positive weight and the complement has $`n`$ colours of equal weight. $`S`$ contains no colour of weight 0, since $`X_i>Y_i`$ there. So $`p=p(n,x)`$, and $`x`$ is fixed by the unique maximiser $`c`$. ∎

**Theorem A7 (speed of convergence).** Let $`D_n`$ be the maximum of $`D`$ over $`n+1`$ colours. Then $`D_n`$ strictly increases in $`n`$, and

```math
\sqrt n\,(l_0-D_n)\to\kappa=\frac{c_*^2}3\int_0^\infty t^4e^{-c_*t-t^2/2}\,dt=0.184909205667\ldots,
```

where $`c_*=1.513994\ldots`$ maximises $`l`$.

*Proof.* With $`h(v)=\ln(1+\sqrt v)-\sqrt v`$ (Lemma A1), $`\ln H_n(t)=n\,h(t^2/n)`$, which strictly decreases in $`n`$, since $`h`$ is strictly convex and $`h(0)=0`$. So $`f_n(c)`$ strictly increases in $`n`$, and so does its maximum $`D_n`$.

Next, $`0\le\ln(1+u)-u+u^2/2\le u^3/3`$ gives $`0\le\ln H_n+t^2/2\le t^3/(3\sqrt n)`$. By $`e^y-1\le ye^y`$,

```math
0\le\sqrt n\,(H_n-e^{-t^2/2})\le\frac{t^3}3H_n\le\frac{t^3}3(1+t)e^{-t},
```

and the middle term $`\sqrt n\,(H_n-e^{-t^2/2})`$ tends to $`(t^3/3)e^{-t^2/2}`$. By dominated convergence $`\sqrt n\,(l(c)-f_n(c))\to(c^2/3)\int t^4e^{-ct-t^2/2}\,dt`$, uniformly for $`c`$ in compact subsets of $`(0,\infty)`$. The maximisers $`c_n`$ of $`f_n`$ tend to $`c_*`$, because $`f_n\le l`$, $`l`$ tends to 0 at 0 and $`\infty`$, and $`\max f_n\to l_0`$. Then $`f_n(c_*)\le D_n=f_n(c_n)`$ and $`l(c_n)\le l_0`$ give

```math
l(c_n)-f_n(c_n)\le l_0-D_n\le l(c_*)-f_n(c_*),
```

and both sides times $`\sqrt n`$ tend to $`\kappa`$. ∎

(Numbers: 0.17886, 0.18432, 0.18485 for $`n=10^2,10^4,10^6`$, from [ref_rate.py](audit-opus/ref_rate.py).)

# Part B. Shoes

Left shoes at draws 1, 3, 5, …, right shoes at draws 2, 4, 6, …, all independent with law $`p`$. $`Y`$ is the colour of the first shoe that completes a left-right match. $`D(p,p)=d_{TV}(X,Y)`$. Put

```math
J(a)=\int_0^\infty e^{-at-t^2}dt,\qquad G(t)=2c\,(e^{-ct}-e^{-2ct})\,e^{-t^2},\qquad \tilde Y(c)=\int_0^\infty G\,dt=2c\,(J(c)-J(2c)),
```

```math
l(c)=\frac{c^2}{1+c^2}-\tilde Y(c)\quad\text{(the paper's } l(c,c)\text{)},\qquad l^*=\max_cl(c)=0.19980867405313229408049432286\ldots
```

From here on, $`l`$ is this function, not the one of Part A.

**Theorem B (Conjectures 4 and 5).** $`\sup_pD(p,p)=l^*`$ over finite and countable colour sets, and $`D(p,p)<l^*`$ for every $`p`$.

## B1. Reduction to one special colour

Fix $`S`$ with $`A,B>0`$. Let $`U`$ and $`V`$ be the first draws that complete a match with colour in $`S`$ and not in $`S`$. $`U\ne V`$ and both are finite almost surely, so $`Y(S)=P(U<V)=1-P(V<U)`$.

**Lemma S1 (merging).** Let $`P,Q>0`$, $`P+Q=1`$, $`r=\sqrt{P^2+Q^2}`$, $`z=1-r`$. For integers $`j,m\ge1`$,

```math
P^jQ^m+Q^jP^m\le z^j+z^m-z^{j+m}.
```

*Proof.* $`PQ=(1-r^2)/2=z(1-z/2)`$. By symmetry let $`m=j+i`$, $`i\ge0`$. Divide by $`z^j`$. The left side is $`(1-z/2)^j(P^i+Q^i)`$. If $`i\ge1`$ it is at most $`P^i+Q^i\le1\le1+z^i-z^{j+i}`$. If $`i=0`$ it is $`2(1-z/2)^j\le2-z\le2-z^j`$. ∎

The left side is the chance of no match among $`j`$ left and $`m`$ right shoes that all have one of two colours with chances $`P,Q`$. The right side is that chance when each shoe is instead "special" with chance $`r`$ and blank (never matching) with chance $`z`$. If $`j=0`$ or $`m=0`$ both chances are 1.

**Lemma S2.** Replace all colours of $`S`$ by one special colour of weight $`a=\sqrt A`$ and put the weight $`p(S)-a\ge0`$ on a blank colour that never matches. Then $`P(U<V)`$ does not increase.

*Proof.* First let $`S`$ be finite and merge two of its colours $`i,j`$ into weight $`\sqrt{p_i^2+p_j^2}`$ plus blank. Condition on which draws have colour $`i`$ or $`j`$, and on the colours of all other draws. This fixes $`V`$. Given this, $`U>d`$ means no match among the other colours of $`S`$ by draw $`d`$, and no $`i`$- or $`j`$-match among the $`i/j`$ draws up to $`d`$. The colours of the $`i/j`$ draws are independent with chances $`p_i/(p_i+p_j)`$ and $`p_j/(p_i+p_j)`$. By Lemma S1 merging can only raise $`P(U>d\mid\text{conditioning})`$, for every $`d`$. Take $`d=V`$: $`P(V<U)`$ does not decrease. Repeat until one colour is left. $`A`$ and the colours outside $`S`$ are unchanged. ∎

**Lemma S3 (Sidorenko for complete bipartite graphs).** Let $`x_1,\ldots,x_M,y_1,\ldots,y_N`$ be independent with one law $`\nu`$. Let $`W(x,y)=0`$ if $`x=y`$ is not blank, and 1 otherwise, and let $`\beta`$ be the sum of $`\nu_j^2`$ over the non-blank colours. Then $`P(\text{no match between an }x\text{ and a }y)\ge(1-\beta)^{MN}`$.

*Proof.* For $`M,N\ge1`$, by Jensen twice,

```math
E\prod_{i,k}W(x_i,y_k)=E_y\Big[\Big(E_x\prod_kW(x,y_k)\Big)^M\Big]\ge\Big(E_xE_y\prod_kW(x,y_k)\Big)^M=\Big(E_x\big[(E_yW(x,y))^N\big]\Big)^M\ge(EW)^{MN}.
```

∎

After Lemma S2 put $`x=a=\sqrt A`$ and $`q=1-x`$ ($`x<1`$ as $`B>0`$). Given the positions of the special shoes, the other shoes are independent with law $`p_j/q`$ outside $`S`$ and blank otherwise, so $`\beta=B/q^2\le1`$. Let $`M,M'`$ be the numbers of non-special left and right shoes before draw $`U`$. Then

```math
Y(S)\ge Y(x,\beta):=E\big[(1-\beta)^{MM'}\big],\qquad c=\sqrt{A/B}=\frac x{q\sqrt\beta}.\qquad\text{(B1)}
```

The law of $`(M,M')`$ depends on $`x`$ only. For infinite $`S`$ apply (B1) to finite subsets and pass to the limit (both sides are continuous).

**Lemma S4.** With $`b=1-\beta`$, $`u_k=qb^k`$, $`a_k=x+u_k`$ (and $`b^0=1`$),

* (i) $`Y(x,\beta)=x\sum_{k\ge0}q^k\big[(1+a_k)a_k^k-(1+u_k)u_k^k\big]`$, and every term is $`\ge0`$;
* (ii) $`Y(x,\beta)`$ decreases in $`\beta`$ and increases in $`x`$;
* (iii) $`E[MM']\le4q^2/x^2`$.

*Proof.* Let $`l,l'`$ be the numbers of non-special shoes before the first special shoe on the left and on the right: independent geometric, $`P(l)=xq^l`$. If $`l\le l'=k`$ the match comes at the $`(k+1)`$-st right shoe, $`M'=k`$ and $`M=l+\mathrm{Bin}(k-l,q)`$. If $`l>l'`$, put $`k=l`$: the match comes at the $`(k+1)`$-st left shoe, $`M=k`$, $`M'=l'+\mathrm{Bin}(k-1-l',q)`$. Since $`E\,b^{k\,\mathrm{Bin}(N,q)}=(x+qb^k)^N=a_k^N`$,

```math
Y=x^2\sum_kq^k\Big[\sum_{l=0}^ku_k^l\,a_k^{k-l}+\sum_{l=0}^{k-1}u_k^l\,a_k^{k-1-l}\Big],
```

and the geometric sums, with $`a_k-u_k=x`$, give (i).

(ii) In $`\beta`$ it is clear. For $`x<x'`$ use one uniform number per shoe, special if below $`x`$ (or $`x'`$). More special shoes make $`U`$ earlier or equal and leave fewer non-special shoes before it.

(iii) Let $`\mu=q/x`$. With $`k=\max(l,l')`$ and $`k\min(l,l')=ll'`$, both cases give

```math
E[MM']\le q\,Ek^2+x\,E[ll']\le q(4\mu^2+2\mu)+x\mu^2-q\,E\min(l,l')^2,
```

using $`E\,l^2=2\mu^2+\mu`$. As $`q\mu=q^2/x=x\mu^2`$, this is at most $`\mu^2(4q+2x+x)=\mu^2(4-x)\le4\mu^2`$. ∎

So Theorem B's upper bound follows from: for all $`0<x<1`$, $`0<\beta\le1`$, $`c=x/(q\sqrt\beta)`$,

```math
\hat D(x,\beta):=\frac{c^2}{1+c^2}-Y(x,\beta)<l^*.\qquad\text{(B2)}
```

Indeed $`D(p,p)=X(S)-Y(S)\le\hat D<l^*`$.

## B2. Proof of (B2)

*A second proof of (B2), added later, is in [shoes-every-n.md](shoes-every-n.md#10-the-second-question-theorem-4), Section 10. It does not use Lemmas S5 and S6. It needs only a short computation in one variable.*

Write $`\varepsilon=\sqrt\beta`$ and $`s=x/q=c\varepsilon`$.

**$`c\le0.49`$:** $`\hat D\le c^2/(1+c^2)\le0.1937`$.

**$`c\ge4`$:** $`1-Y\le\beta E[MM']\le4/c^2`$ by $`1-(1-\beta)^N\le N\beta`$, so $`\hat D\le4/c^2-1/(1+c^2)`$, which decreases in $`c`$ and is at most 0.1912.

**Lemma S5 ($`0.01\le\varepsilon\le1`$, $`0.49\le c\le4`$; computation).** By Lemma S4 (ii), on a box $`s_0\le s\le s_1`$, $`e_0\le\varepsilon\le e_1`$ we have $`\hat D\le X(s_1/e_0)-Y(s_0,e_1)`$ with $`X(c)=c^2/(1+c^2)`$, and cutting off the sum in (i) keeps a lower bound for $`Y`$. [shoes_boxes.py](checks/shoes_boxes.py) covers the region with 28,489 boxes. 2,717 need only $`X`$ or lie outside the $`c`$-range. The other 25,772 pass $`X-Y<0.199808674053<l^*`$, checked again one by one in 80-bit ball arithmetic (Arb) with separate code for the sum. The double-precision run chooses the boxes and settles the 2,717 trivial ones (one evaluation of $`X`$, tolerance $`10^{-9}`$). Box edges are widened by $`10^{-13}`$ to cover gaps.

**Lemma S6 ($`0<\varepsilon\le0.01`$, $`0.49\le c\le4`$).** Put $`t=\varepsilon k`$ and $`E_0=0.01`$, and let $`y_k`$ be the $`k`$-th term of Lemma S4 (i). For $`t\le1/(2\varepsilon)`$,

```math
y_k\ge\varepsilon\,\big[G(t)+\varepsilon R(t)-\varepsilon^2h(t)\big],
```

where, with $`e_1=e^{-ct-t^2}`$ and $`e_2=e^{-2ct-t^2}`$,

```math
\begin{aligned}
E_1&=\tfrac12c^2t-c+ct^2-\tfrac12t^3-\tfrac12t, & H_1&=\tfrac13c^3t+c^2t^2+\frac{t^4}{3(1-d)}+\tfrac14t^2,\\
E_2&=c^2t-c-\tfrac12(t+c), & H_2&=\tfrac34c^2+\tfrac14(t+c)^2,\\
R&=2c\,(e_1E_1-e_2E_2), & h&=2c\Big(e_1H_1+e_2\big[H_2+\tfrac12(|E_2|+E_0H_2)^2\exp(E_0E_2^++E_0^2H_2)\big]\Big),
\end{aligned}
```

and $`d`$ is any upper bound $`<1`$ for $`t\varepsilon`$ ($`d=0.06`$ for $`t\le6`$, $`d=1/2`$ otherwise).

*Proof.* As $`x=c\varepsilon q`$, $`y_k=\varepsilon c\,q^{k+1}[(1+a_k)a_k^k-(1+u_k)u_k^k]`$.

First term. $`(k+1)\ln(1+s)\le(k+1)(s-s^2/2+s^3/3)`$ and $`s\le0.04`$, so $`\ln q^{k+1}\ge-ct+\varepsilon(c^2t/2-c)-\varepsilon^2c^3t/3`$. Next, $`a_k=1-q(1-b^k)\ge1-qt\varepsilon`$, because $`1-b^k\le k\varepsilon^2`$. So $`k\ln a_k\ge-qt^2-\varepsilon t^3/2-\varepsilon^2t^4/(3(1-d))`$, and $`-qt^2\ge-t^2+st^2-s^2t^2`$. Also $`(1+a_k)/2\ge1-t\varepsilon/2\ge\exp(-t\varepsilon/2-t^2\varepsilon^2/4)`$. Multiply, and use $`e^y\ge1+y`$:

```math
c\,q^{k+1}(1+a_k)a_k^k\ge2c\,e_1(1+\varepsilon E_1-\varepsilon^2H_1).
```

Second term. $`u_k^k=q^kb^{k^2}\le q^ke^{-t^2}`$, and $`q^{2k+1}\le\exp(-(2k+1)(s-s^2/2))=\exp(-2ct+\varepsilon(c^2t-c)+\varepsilon^2c^2/2)`$. $`u_k\le\exp(-\varepsilon t-\ln(1+s))`$, so

```math
\tfrac12(1+u_k)\le1-\tfrac12(\varepsilon t+s)+\tfrac14s^2+\tfrac14(\varepsilon t+s)^2\le\exp\!\Big(-\tfrac12\varepsilon(t+c)+\varepsilon^2\big[\tfrac14c^2+\tfrac14(t+c)^2\big]\Big).
```

So the second term is $`\le2c\,e_2e^y`$ with $`y=\varepsilon E_2+\varepsilon^2H_2`$. Use $`e^y\le1+y+(y^2/2)e^{y^+}`$. ∎

**Summing over the lattice $`t=\varepsilon k`$.** All $`y_k\ge0`$. The trapezoid rule with $`G(0)=0`$ loses at most $`(\varepsilon^2/8)\int|G''|`$. For $`R`$ it loses at most $`(\varepsilon/2)\int|R'|`$, and the end term $`R(0)/2=c^2/2`$ is favourable. Therefore

```math
\frac{Y-\tilde Y(c)}\varepsilon\ge\int_0^6R-\varepsilon\Big[\tfrac18\int_0^6|G''|+\tfrac12\int_0^6|R'|+\sum_{\varepsilon k\le6}\varepsilon h(\varepsilon k)\Big]-10^{-8}.\qquad\text{(B3)}
```

The $`10^{-8}`$ covers all that lies beyond $`t=6`$: there $`|R|+|G''|+|R'|+h\le110\,t^4e^{-0.94t^2}`$ by bounding each polynomial for $`c\le4`$, the total is below $`10^{-9}`$, and the part of $`G`$ beyond $`t=1/(2\varepsilon)-\varepsilon`$, divided by $`\varepsilon`$, is below $`e^{-2000}`$.

[shoes_small_eps.py](checks/shoes_small_eps.py) evaluates (B3) in Arb with 2,500 boxes for $`c`$ covering $`[0.49,4]`$. In each box it encloses $`\int R`$ by the midpoint rule with error $`dt/4\cdot\int\sup|R'|`$, and the other integrals by suprema over cells (a cell of width $`w`$ has at most $`w/\varepsilon+1`$ lattice points). It proves

```math
\text{(right side of (B3))}+\frac{\max(0,\,l^*-l(c))}{E_0}\ge0.052>0.
```

Hence $`\hat D=l(c)-(Y-\tilde Y(c))<l^*`$. (In boxes where $`l^*-l(c)`$ gets no credit, this uses only $`l(c)\le l^*`$.) ∎

**Second programs.** The referee certified both lemmas again with programs written from the statements: [ref_s5b.cpp](audit-opus/ref_s5b.cpp) for S5 (C++ with directed rounding, no Arb) and [ref_s6b.py](audit-opus/ref_s6b.py) for S6 (automatic Taylor expansion in Arb for $`t\le6`$; for $`t>6`$ it relies on the expansion by hand above; for all $`t`$ it uses the comparison of sum and integral above).

## B3. The bound is reached in the limit

Let $`p^{(n)}=p(n,x)`$ with $`x=c/(c+\sqrt n)`$. The numbers $`l,l'`$ of Lemma S4 divided by $`\sqrt n`$ tend to independent exponentials with mean $`1/c`$, so $`\max(l,l')/\sqrt n\to T`$ with density $`2c(e^{-ct}-e^{-2ct})`$, and $`M,M'=\max(l,l')+O_P(1)`$. Given $`M,M'`$, the $`M`$ left ordinary shoes show $`K=M-O_P(1)`$ different colours, and the chance that no right one matches is $`E(1-K/n)^{M'}`$, which tends to $`e^{-T^2}`$. By bounded convergence $`Y(0)\to\tilde Y(c)`$, while $`X(0)=c^2/(1+c^2)`$. So $`D(p^{(n)},p^{(n)})\ge X(0)-Y(0)\to l(c)`$. Take $`c=1.56223944\ldots`$, the maximiser. With (B2) this proves Theorem B. The digits of $`l^*`$ are from [constants.py](checks/constants.py). (The paper's Theorem 3 states this limit with a sketched proof.)

## B4. A bound for Conjecture 4 without a computer

**$`D(p,p)\le161/162`$.** Let $`s=\sqrt{s_2}`$. If $`s>1/3`$, the first pair alone gives $`Y_i\ge p_i^2=s^2X_i>X_i/9`$ (for $`p_i>0`$).

If $`s\le1/3`$ let $`m=\lfloor1/(3s)\rfloor\ge1/(6s)`$. For left position $`j`$ and right position $`k`$ among the first $`m`$ of each, let $`E_{jk}`$ be the event that both have colour $`i`$, no other of these $`2m`$ shoes has colour $`i`$, and no other colour matches. These $`m^2`$ events are disjoint and force $`Y=i`$. Given that both have colour $`i`$, the chance that another shoe has colour $`i`$ is at most $`2(m-1)p_i\le2/3`$, and the chance that another colour matches is at most $`m^2s^2\le1/9`$. So $`Y_i\ge m^2p_i^2\cdot\frac29\ge X_i/162`$.

In both cases $`Y_i\ge X_i/162`$ for all $`i`$. ∎

## B5. Extra: shoes with a fair coin

This version is our addition. It is not a conjecture of the paper.

If each draw is a left or a right shoe with chance $`1/2`$, independently, left and right arrivals of all colours become independent Poisson processes, and colour $`i`$ is unmatched at time $`t`$ (rate $`p_i`$ on each side) with chance $`2e^{-u}-e^{-2u}`$, $`u=p_it`$. As a function of $`v=p_i^2`$ the logarithm has derivative

```math
-t^2\cdot\frac{1-e^{-u}}{u\,(2-e^{-u})},
```

a product of two decreasing positive factors in $`u`$ with a minus sign, so it is strictly convex, with slope $`-t^2`$ at 0.

The paper's Lemma 1 (socks) is replaced as follows. With $`g(u)=2e^{-u}-e^{-2u}`$ and $`\varphi=-(\ln g)'=2(1-e^{-u})/(2-e^{-u})`$,

```math
\frac{Y_i}{p_i^2}=\int_0^\infty t\cdot\frac{\varphi(p_it)}{p_it}\prod_jg(p_jt)\,dt,
```

which strictly decreases in $`p_i`$ because $`\varphi(u)/u`$ does. So $`X(0)>Y(0)`$ for $`p(n,x)`$ if $`x>1/(n+1)`$, and $`X(0)\le Y(0)`$ if $`x\le1/(n+1)`$. With this, the proofs of A2 to A5 apply: for every $`n`$ a maximiser on $`n+1`$ colours has the form $`p(n,x)`$, and the supremum is the same $`l^*`$. Step 4 of Theorem A6 up to its last sentence applies too, because the logarithm is strictly convex and $`T'`$, $`V'`$ have positive densities. So every maximiser on $`n+1`$ colours has this form, up to the names of the colours. (Uniqueness of $`x`$ is not claimed.)
