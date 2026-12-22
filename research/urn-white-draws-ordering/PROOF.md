# Proofs

The [README](README.md) has the credits and the checking status. Sections 1 to 5 give the main proof, by exponential clocks. Section 6 gives a second, elementary proof for the mean values. Section 7 proves the limit in Conjecture 4.1. Section 8 says how much was in the literature.

## 1. The urn

An urn holds R red and W white balls, $`N=R+W`$. A ball is drawn at random and its colour is noted. A drawn white ball is kept out with probability w and put back otherwise. A drawn red ball is kept out with probability r and put back otherwise. All these choices are independent. This is repeated, and $`X_n`$ is the number of white balls among the first n draws. We write $`X_n^{r,w}(R,W)`$ if the parameters matter, and

```math
E_{r,w}(n,R,W)=\mathbb E\,X_n^{r,w}(R,W).
```

R and W may be 0, and r and w may be any numbers from 0 to 1, both ends included.

**The empty urn.** At most one ball leaves per draw. So the urn is never empty before draw n if $`n\le N`$. For $`n>N`$ it can run empty, if every colour that is there at the start is kept out with positive probability. We then agree that there are no more draws, and $`X_n`$ counts the white draws that took place. The source has $`n\le\min(R,W)`$, where this does not occur.

**Exchanging colours.** For $`n\le N`$ the number of red draws is $`n-X_n`$. So

```math
E_{r,w}(n,R,W)=n-E_{w,r}(n,W,R).\qquad\text{(1)}
```

## 2. The clocks

This is Herman Rubin's exponential embedding, published by Davis in 1990. Athreya and Karlin used a related embedding in 1968.

Exp(m) is the exponential law with rate $`m>0`$, that is $`P(A>t)=e^{-mt}`$. If A has the law Exp(1), then A/m has the law Exp(m). We read $`A/0`$ and an Exp(0) time as ∞: this clock never rings.

**Lemma 1 (race).** Let A and B be independent with the laws Exp(a) and Exp(b), $`a,b\ge0`$, not both 0. Then $`P(A<B)=a/(a+b)`$. Given $`A<B`$ and the value of A, the rest $`B-A`$ has the law Exp(b). The same holds with A and B exchanged.

*Proof.* If $`a=0`$ or $`b=0`$ the first statement is clear. For $`a,b>0`$ it is $`\int_0^\infty ae^{-at}e^{-bt}\,dt=a/(a+b)`$. The second statement is the lack of memory: $`P(B>t+s\mid B>t)=e^{-bs}`$. (For $`b=0`$ the rest is ∞.) ∎

**Construction.** Take independent random numbers $`A_1,A_2,\dots`$ and $`B_1,B_2,\dots`$ with the law Exp(1), and $`U_1,U_2,\dots`$ and $`V_1,V_2,\dots`$ uniform on [0, 1). The A and U belong to white, the B and V to red.

*White.* Put $`m_0=W`$ and, for $`i\ge1`$,

```math
m_i=\max\bigl(W-\#\{j\le i:U_j<w\},\,0\bigr),\qquad
S_k=\sum_{i=1}^{k}\frac{A_i}{m_{i-1}} .
```

So $`S_1<S_2<\cdots`$ are the times of the white rings. While m white balls are in the urn the white clock runs at the rate m. (This is the first ring among m independent clocks with the rate 1, one for each ball, as in the README.) At the k-th white ring one white ball is drawn, and it is kept out if $`U_k<w`$, which has probability w. If no white ball is left, then all further times are ∞.

*Red.* In the same way $`\ell_0=R`$, $`\ell_i=\max(R-\#\{j\le i:V_j<r\},0)`$ and $`T_k=\sum_{i\le k}B_i/\ell_{i-1}`$.

**The white times depend only on W and w, the red times only on R and r, and the two are independent.** This is the point of the method.

**Proposition 2 (embedding).** Put the finite white and red ring times in one list by size. The colours in this list have the same law as the colours of the draws from the urn.

*Proof.* Two finite ring times are different with probability 1, because they are independent between the colours and have densities. We show by induction on L: given the colours and coins of the first L rings, which leave a white and b red balls in the urn, the waiting times from the L-th ring to the next white and to the next red ring are independent with the laws Exp(a) and Exp(b).

For $`L=0`$ these are $`A_1/W`$ and $`B_1/R`$. Suppose that the statement holds for L, and that a and b are not both 0. By Lemma 1 the next ring is white with probability $`a/(a+b)`$, as in the urn. Suppose that it is white. By Lemma 1 the remaining waiting time for red has the law Exp(b) again, whatever the time of the white ring was. The number of red balls has not changed. The coin of this white draw has not been used before. It keeps the ball out with probability w, as in the urn, and leaves a′ white balls. The time to the next white ring is a fresh Exp(1) number divided by a′. So it has the law Exp(a′) and is independent of everything before. The case of a red ring is the same. If a and b are both 0, there are no more rings and no more draws. ∎

From now on $`X_n`$ is the number of white rings among the first n rings.

**Lemma 3.** For $`1\le k\le n`$, with probability 1: $`X_n\ge k`$ exactly when $`S_k<T_{n-k+1}`$. (Here ∞ < ∞ is false.)

*Proof.* Let $`S_k<T_{n-k+1}`$. Up to the time $`S_k`$ there were k white and at most $`n-k`$ red rings, so the k-th white ring is among the first n. Conversely, suppose that $`S_k<T_{n-k+1}`$ is false. If $`T_{n-k+1}`$ is finite, then $`n-k+1`$ red rings came before the k-th white one (or that one never comes). So among the first n rings at least $`n-k+1`$ are red, or fewer than k white rings occur at all. In both cases $`X_n\le k-1`$. If both times are ∞, the k-th white ring never comes, and again $`X_n\le k-1`$. ∎

## 3. The whole distribution is ordered

**Theorem 1.** Let $`0\le r\le r'\le1`$ and $`0\le w'\le w\le1`$, let $`R'\le R`$ and $`W\le W'`$. Then for all $`n\ge1`$ and all k

```math
P\bigl(X_n^{r,w}(R,W)\ge k\bigr)\ \le\ P\bigl(X_n^{r',w'}(R',W')\ge k\bigr).
```

In words: if more red balls are kept out, or more white balls are put back, or there are fewer red or more white balls at the start, then the number of white draws goes up in the stochastic order. The two urns can even be coupled so that **after every draw** the second one has shown at least as many white balls as the first.

*Proof.* Use the same numbers A, B, U, V for both urns. The number of $`j\le i`$ with $`U_j<w`$ can only go down when w goes down. So $`m_i\le m_i'`$ for all i, and hence $`S_k\ge S_k'`$ for all k. In the same way, the number of $`j\le i`$ with $`V_j<r`$ can only go up when r goes up. So $`\ell_i\ge\ell_i'`$ and $`T_j\le T_j'`$. If $`S_k<T_{n-k+1}`$, then

```math
S_k'\le S_k<T_{n-k+1}\le T_{n-k+1}' .
```

By Lemma 3 this means: if the first urn has at least k white draws among the first n, so has the second. This holds for all k and n at once. (If an urn runs empty, its last count is kept.) ∎

No condition on n is needed, and no bound on the difference between two urns.

**Independence in a table.** By Lemma 3, $`P(X_n=0)=P(T_n\le S_1)`$ does not depend on w, and $`P(X_n=n)=P(S_n<T_1)`$ does not depend on r. One sees the same directly from the urn, since before the first white draw w plays no part. In Table 2 of the source (p. 296) the three rows with r = 0.5 have the same P(X = 0), and the three rows with w = 0.5 have the same P(X = 3), up to rounding.

## 4. Strict inequalities

**Theorem 2.** Let $`n\le R+W`$.

1. Let $`R,W\ge1`$ and $`n\ge2`$. Then $`E_{r,w}(n,R,W)`$ is strictly decreasing in w and strictly increasing in r on [0, 1].
2. Let $`R\ge1`$, $`W\ge0`$ and $`n\ge1`$. Then $`E_{r,w}(n,R,W)<E_{r,w}(n,R,W+1)`$.
3. Let $`W\ge1`$, $`R\ge0`$ and $`n\ge1`$. Then $`E_{r,w}(n,R+1,W)<E_{r,w}(n,R,W)`$.

*Proof.* We have $`\mathbb E\,X_n=\sum_{k=1}^nP(X_n\ge k)`$. By Theorem 1 every term is ordered in the right direction. So it is enough to find one k with a strict inequality. In both cases below we compare two urns with the same red side, coupled as in Section 3, so that $`S_k\le S_k'`$ (the dash now marks the urn with fewer white draws). Put $`j=n-k+1`$.

We choose k so that $`1\le j\le R`$. Then $`T_j`$ is finite, because $`\ell_{i-1}\ge R-(i-1)\ge1`$ for $`i\le j`$. Given the coins V it is a sum of exponential times with positive rates, so its density is positive on (0, ∞). It is independent of the white side. **So it is enough to show that $`S_k<\infty`$ and $`S_k<S_k'`$ hold together with positive probability:** then $`T_j`$ falls between them with positive probability. When that happens, $`X_n\ge k`$ but $`X_n'<k`$.

*Part 1, decreasing in w.* Let $`w<w'`$. Take $`k=\max(2,\,n-R+1)`$. Then $`2\le k\le n`$ and $`j=\min(n-1,R)`$, so $`1\le j\le R`$. Consider the event $`w\le U_1<w'`$, which has probability $`w'-w>0`$. On it the first white ball drawn is put back for w and kept out for w′. So $`m_1=W`$ and $`m_1'=W-1`$. We have $`m_0=W\ge1`$. For $`1\le i\le k-1`$ at most $`i-1\le k-2`$ white balls have left the urn with w, and $`k-2\le\max(0,W-1)=W-1`$, because $`n\le R+W`$. Hence $`m_i\ge1`$ and $`S_k`$ is finite. The second term of $`S_k`$ is $`A_2/W`$, that of $`S_k'`$ is $`A_2/(W-1)`$, which is larger or ∞. The other terms are not smaller in $`S_k'`$. So $`S_k<S_k'`$.

*Part 1, increasing in r.* This follows from the statement on w and (1).

*Part 2.* Compare W + 1 (without dash) with W (with dash). Take $`k=\max(1,\,n-R+1)`$. Then $`1\le k\le n`$ and $`j=\min(n,R)`$. Before the k-th white ring at most $`k-1\le\max(0,W)=W`$ white balls have left the urn that starts with W + 1. So $`m_i\ge1`$ for $`i\le k-1`$, and $`S_k`$ is always finite. Already the first terms are $`A_1/(W+1)<A_1/W`$ (∞ for W = 0). So $`S_k<S_k'`$ always.

*Part 3.* This follows from Part 2 and (1). ∎

For $`n=1`$ the mean is W/N for all r and w, so Part 1 needs $`n\ge2`$. If $`R=0`$, all draws are white, so Part 2 needs $`R\ge1`$.

## 5. The statements of the source

**Corollary 3 (Conjecture 5.3).** Let $`R,W\ge1`$ and $`1\le n\le R+W`$. For all r and w in [0, 1]

```math
E_{0,1}(n,R,W)\le E_{r,w}(n,R,W)\le E_{1,0}(n,R,W).
```

For $`n\ge2`$ equality holds on the left only for $`(r,w)=(0,1)`$, and on the right only for $`(r,w)=(1,0)`$.

*Proof.* Change one of the two numbers r and w after the other and use Theorems 1 and 2. ∎ The source has $`2\le n\le\min(R,W)`$.

**Corollary 4 (inequality (28)).** For $`2\le n\le\min(R,W)`$ we have $`E_{r,w}(n-1,R,W-1)<E_{r,w}(n-1,R,W)`$.

*Proof.* This is Part 2 of Theorem 2 with $`n-1`$ draws and $`W-1`$ white balls. ∎

**Corollary 5.** Let $`R,W\ge1`$ and $`n\le R+W`$. If $`r\ge w`$, then $`E_{r,w}(n,R,W)\ge nW/N`$. If $`r\le w`$, then $`E_{r,w}(n,R,W)\le nW/N`$. For $`n\le\min(R,W)`$ and all r and w

```math
\frac45\cdot\frac{nW}{N}\;<\;E_{r,w}(n,R,W)\;<\;n-\frac45\cdot\frac{nR}{N}.
```

*Proof.* For $`r=w`$ the mean is $`nW/N`$, by Theorem 5.1 of the source. For the first part compare (r, w) with (w, w). For the second part combine Corollary 3 with Theorem 1.1 of the source, which says $`E_{0,1}(n,R,W)>\frac45\,nW/N`$, and use (1) for the upper bound. ∎

## 6. Second proof, for the mean values only

This proof uses only the recurrence of the source and no clocks. It gives the inequalities ≤ of Section 5. Fix r and w and write E for $`E_{r,w}`$. For $`n\le R+W`$ put

```math
a_n(R,W)=E(n,R,W+1)-E(n,R,W),\qquad b_n(R,W)=E(n,R,W)-E(n,R+1,W).
```

**Proposition 6.** For $`0\le n\le R+W`$ we have $`a_n\ge0`$, $`b_n\ge0`$, $`w\,a_n\le1`$ and $`r\,b_n\le1`$.

*Proof.* Induction on n, for all r, w, R, W together. For $`n=0`$ all is 0. By (1), $`b_n(R,W)`$ for (r, w) is $`a_n(W,R)`$ for (w, r). So it is enough to treat $`a_n`$. Let $`n\ge1`$ and

```math
p=\frac WN,\qquad p'=\frac{W+1}{N+1},\qquad s=p'-p=\frac{R}{N(N+1)}\ge0 .
```

Condition both means on the first draw, as in equation (25) of the source. Write $`p'=p+s`$ and $`1-p=(1-p')+s`$ and collect terms. With $`n-1`$ draws in all terms on the right, so $`a=a_{n-1}`$ and $`b=b_{n-1}`$, this gives

```math
\begin{aligned}
a_n(R,W)={}&p\,\bigl[w\,a(R,W-1)+(1-w)\,a(R,W)\bigr]\\
&+(1-p')\,\bigl[r\,a(R-1,W)+(1-r)\,a(R,W)\bigr]\\
&+s\,\bigl[1+(1-w)\,a(R,W)-r\,b(R-1,W)\bigr].
\end{aligned}
```

For the last bracket: a white first draw from the larger urn together with a red one from the smaller urn gives the difference $`1+wE(R,W)+(1-w)E(R,W+1)-rE(R-1,W)-(1-r)E(R,W)`$, which is the bracket. If $`W=0`$ then $`p=0`$, and if $`R=0`$ then $`1-p'=s=0`$. So terms with −1 balls do not occur. All other terms have $`n-1`$ draws from at least $`N-1\ge n-1`$ balls, as the induction needs.

*Lower bound.* All terms are at least 0, because $`r\,b\le1`$.

*Upper bound.* Multiply by w and drop $`-r\,b`$. By induction each $`w\,a\le1`$, so the first two brackets become at most 1. The third becomes at most $`w+(1-w)\,(w\,a)\le w+(1-w)=1`$. So $`w\,a_n\le p+(1-p')+s=1`$. ∎

The factor w is needed. Four draws from four red balls and one white ball, with r = 1 and w = 0, give 33803/30000 > 1 white draws on average. Without the white ball there are none.

**Proposition 7.** For $`r\le r'`$, $`w\ge w'`$ and $`n\le R+W`$ we have $`E_{r,w}(n,R,W)\le E_{r',w'}(n,R,W)`$.

*Proof.* Induction on n. Write E and E′ for the two means, and take $`n-1`$ draws on the right sides. The recurrence and the induction hypothesis give

```math
E'(n,R,W)\ \ge\ p\,\bigl[1+w'E(R,W-1)+(1-w')E(R,W)\bigr]+(1-p)\,\bigl[r'E(R-1,W)+(1-r')E(R,W)\bigr].
```

The first bracket is $`1+E(R,W)-w'a(R,W-1)`$. As $`a\ge0`$ this is at least $`1+E(R,W)-w\,a(R,W-1)`$. The second bracket is $`E(R,W)+r'b(R-1,W)\ge E(R,W)+r\,b(R-1,W)`$. With these two lower bounds the right side becomes $`E(n,R,W)`$. ∎

## 7. The limit in Conjecture 4.1

Now $`r=0`$ and $`w=1`$: white balls are kept out, red balls are put back. The source puts $`c(n,R,W)=E_{0,1}(n,R,W)\big/\frac{nW}{N}`$. To avoid a clash with the number W of white balls, let Ω = 0.567143… be the solution of $`\Omega e^\Omega=1`$. This is Lambert's function at 1.

**Proposition 8.** $`\displaystyle\lim_{n\to\infty}c(n,n,n)=2-2\Omega=2-2e^{-\Omega}=0.865713\ldots`$

*Proof.* Start with n red and n white balls. After i white draws there are $`n-i`$ white and n red balls, whatever the order was. So the number $`G_i`$ of draws from there up to and including the next white one is geometric with success probability $`p_i=\frac{n-i}{2n-i}`$, and $`G_0,G_1,\dots,G_{n-1}`$ are independent. Let $`D_k=G_0+\dots+G_{k-1}`$. Then $`X_n\ge k`$ exactly when $`D_k\le n`$.

Fix x with $`0<x<1`$ and put $`k=\lfloor xn\rfloor`$. Then

```math
\mathbb E\,D_k=\sum_{i<k}\frac{2n-i}{n-i}=k+n\sum_{i<k}\frac1{n-i}=n\bigl(x-\log(1-x)\bigr)+O(1),
```

```math
\mathrm{Var}\,D_k=\sum_{i<k}\frac{1-p_i}{p_i^2}=\sum_{i<k}\frac{n(2n-i)}{(n-i)^2}\le xn\cdot\frac{2n^2}{(1-x)^2n^2}=\frac{2x}{(1-x)^2}\,n .
```

By Chebyshev's inequality $`D_k/n`$ tends to $`\varphi(x)=x-\log(1-x)`$ in probability. The function φ is continuous and strictly increasing on [0, 1), from 0 to ∞. Let α be the point with $`\varphi(\alpha)=1`$. For $`x<\alpha`$ we get $`P(X_n\ge\lfloor xn\rfloor)\to1`$, and for $`\alpha<x<1`$ we get $`P(X_n\ge\lfloor xn\rfloor)\to0`$. So $`X_n/n\to\alpha`$ in probability. As $`0\le X_n/n\le1`$, also $`\mathbb E\,X_n/n\to\alpha`$. Finally $`c(n,n,n)=\mathbb E\,X_n/(n/2)\to2\alpha`$. With $`y=1-\alpha`$ the equation $`\varphi(\alpha)=1`$ says $`y=-\log y`$, that is $`ye^y=1`$. So $`y=\Omega`$. ∎

**What this gives and what it does not.** No constant above $`2-2\Omega`$ can be a lower bound for all $`c(n,R,W)`$. By Theorem 1.1 of the source 4/5 is a lower bound. By Lemma 3.1 of the source the best one is the infimum of the numbers $`c(n,n,n)`$. That it equals $`2-2\Omega`$ would follow if $`c(n,n,n)`$ decreases, as the authors conjecture. **This we do not prove.**

## 8. How much was known

- **The method is classical.** Independent exponential clocks for the colours of an urn are Rubin's idea, published in B. Davis, [*Reinforced random walk*](https://doi.org/10.1007/BF01197845), Probab. Theory Related Fields 84 (1990), 203–229. Before that K. Athreya and S. Karlin, [*Embedding of urn schemes into continuous time Markov branching processes and related limit theorems*](https://doi.org/10.1214/aoms/1177698013), Ann. Math. Statist. 39 (1968), 1801–1817. We cite both from Robin Pemantle's [survey](https://arxiv.org/abs/math/0610076), pp. 8–9 and Theorem 3.6 on p. 23. Markus Kuba and Alois Panholzer use the same device for urns that lose balls ([arXiv:1110.2425](https://arxiv.org/abs/1110.2425), Section 3.1, p. 9).
- **After the embedding Theorem 1 is an exercise:** the white times depend on the white side only, and one compares sums term by term.
- **The limit** is a routine law of large numbers. The value and the idea of the waiting times between white draws are the authors'. According to a comment in a [Lean file](https://github.com/cmu-l3/reuF2F/blob/main/lean/reuF2F/burden2024selecting.lean) of the project cmu-l3/reuF2F, an online argument of November 2025 already treats the limit. We could not find it, and do not claim the limit as new.
