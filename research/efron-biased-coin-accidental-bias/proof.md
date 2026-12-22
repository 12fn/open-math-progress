# Worst accidental bias for Efron's biased coin

## Theorem

Start with $`S_0=0`$, write $`S_j=\sum_{r=1}^j T_r`$, and let $`T_j`$ take values in $`\{-1,1\}`$. Given the entire past, the next sign is fair at zero and moves $`S`$ toward zero with probability $`p`$ elsewhere. Let $`\Sigma_n`$ be the covariance matrix of the first $`n`$ signs. For every integer $`n\ge2`$ and real $`1/2\le p\le1`$,
```math
\max_{\|z\|_2=1}\mathbb E (z^\top T)^2
=\lambda_{\max}(\Sigma_n)=2p.
```
Here $`T=(T_1,\ldots,T_n)^\top`$. A maximizer is $`(e_1-e_2)/\sqrt2`$.

This proves the conjecture in [Markaryan and Rosenberger, §4.3](https://arxiv.org/pdf/1010.0483#page=10). Their Theorem 4.1 and Appendix C already give this eigenpair and maximality for $`n=2`$, and a footnote there reports maximality for $`n=3,4`$. We include two checks of the diagonal, a local one used in the formalization and a parity argument that also yields a spectral gap.

## 1. A sum of squares

Write $`q=1-p`$, $`a=2p-1`$, and $`\sigma(s)=\mathrm{sgn}(s)`$, with $`\sigma(0)=0`$. Reflection of a path preserves its probability, so $`\mathbb E T_i=0`$. The conditional mean of $`T_j`$ is $`-a\sigma(S_{j-1})`$. Thus
```math
2pI-\Sigma_n=aK,\qquad K_{ii}=1,\qquad
K_{ij}=K_{ji}=\mathbb E[T_i\sigma(S_{j-1})]\quad (i<j).
\qquad\text{(1)}
```
In particular $`|K_{ij}|\le1`$. This definition avoids dividing by $`a`$.

Use the upper triangle, with $`K_{0j}=K_{i,n+1}=0`$, including the corner. Put
```math
D_{ij}=K_{ij}-K_{i-1,j},\qquad
w_{ij}=D_{ij}-D_{i,j+1}\qquad(1\le i\le j\le n),
```
where $`D_{i,n+1}=0`$. For $`r\le s`$,
```math
\sum_{i=1}^r\sum_{j=s}^n w_{ij}
=\sum_{i=1}^r D_{is}=K_{rs}.
```
The intervals in this sum are exactly those containing both indices. By symmetry,
```math
z^\top(2pI-\Sigma_n)z
= a\sum_{1\le i\le j\le n} w_{ij}
\left(\sum_{r=i}^j z_r\right)^2.
\qquad\text{(2)}
```
It remains to prove $`w_{ij}\ge0`$.

The passage from nonnegative mixed differences to (2) is a routine double summation. The content is the sign of $`w_{ij}`$.

## 2. The two-step cancellation

For a fresh chain started at state $`s`$, let $`g_t(s)=\mathbb E_s\sigma(S_t)`$ and $`f_t=g_t(1)`$ for $`t\ge0`$. Reflection gives $`g_t(-s)=-g_t(s)`$. Starting at 1, let $`\tau`$ be the first hit of zero, possibly infinite. On $`\{\tau>t\}`$ the state is positive. For each first hit time $`u\le t`$, the continuations from zero cancel by reflection. Hence
```math
f_t=\Pr_1(\tau>t),\qquad 1=f_0\ge f_1\ge\cdots\ge0.
```
Define
```math
m_1=1,\qquad m_i=pa\,\Pr(|S_{i-2}|=1)\quad(i\ge2).
```
We claim
```math
D_{ij}=m_i f_{j-i-1}\qquad(i<j).\qquad\text{(3)}
```
For $`i=1`$ this follows by conditioning on the fair first sign. For $`i\ge2`$ the expectation for $`D_{ij}`$ contains the factor $`T_i-T_{i-1}`$. Starting at $`S_{i-2}=s`$, equal steps contribute zero. The two opposite-step paths return to $`s`$, so both have the same expected subsequent sign $`g_{j-i-1}(s)`$. At $`|s|\ge2`$ the paths have identical probability $`pq`$, and at $`s=0`$ the subsequent expectation is zero. At $`s=1`$, the path $`(-1,+1)`$ has probability $`p/2`$ and difference $`2`$. The path $`(+1,-1)`$ has probability $`qp`$ and difference $`-2`$. Their combined contribution is
```math
(p-2qp)g_{j-i-1}(1)=pa f_{j-i-1}.
```
At $`-1`$ both signs in the product reverse. Averaging proves (3). These calculations use transition probabilities starting from a state and apply even if some states are unreachable.

Now $`m_i\ge0`$. For $`i<j<n`$, (3) makes $`w_{ij}`$ a nonnegative multiple of a survival decrement. For $`i<j=n`$, it gives $`w_{in}=D_{in}\ge0`$.

## 3. The diagonal

For $`i<n`$, (3) gives $`D_{i,i+1}=m_i`$, so it suffices to show $`D_{ii}\ge m_i`$. This also handles $`i=n`$, where $`w_{nn}=D_{nn}`$. For $`i=1`$ equality holds. For $`i\ge2`$ let
```math
b(s)=\mathbb E_s[T_1\sigma(S_1)]
=\begin{cases}
1 & s=0,\\
q & |s|=1,\\
-a & |s|\ge2.
\end{cases}
```
Indeed a balancing step from distance one lands at zero, and from greater distances the sign cannot change in one step. Since $`q+pa\le q+p=1`$,
```math
b(s)+pa\,\mathbf1_{\{|s|=1\}}\le1.
```
Taking expectations at $`S_{i-2}`$ gives $`K_{i-1,i}+m_i\le1`$, as required.

**Parity check.** When $`i<n`$ is even, $`S_{i-2}`$ is even and $`m_i=0`$, leaving $`w_{ii}=1-K_{i-1,i}`$. When $`i<n`$ is odd, $`S_{i-1}`$ is even. From every even state the conditional expected sign after one step equals the present sign, including at zero by fairness. As $`T_{i-1}`$ is already known for $`i>1`$, this gives $`K_{i-1,i}=K_{i-1,i+1}`$. The boundary row gives the same equality for $`i=1`$. Thus $`w_{ii}=1-K_{i,i+1}`$. In the last column $`w_{nn}=1-K_{n-1,n}`$ regardless of parity. All three expressions are nonnegative.

## 4. Attainment

Equation (2) proves the upper bound. Also $`K_{12}=\mathbb E[T_1\sigma(T_1)]=1=K_{11}=K_{22}`$. For $`j>2`$, (3) gives $`K_{2j}-K_{1j}=0`$ because $`S_0=0`$. Hence $`K(e_1-e_2)=0`$ even for $`n=2`$, and (1) gives the desired eigenvector. The equality with the worst unit-vector second moment follows from centering and the real symmetric Rayleigh principle. At $`p=1/2`$, (1) gives the identity matrix. At $`p=1`$ successive pairs consist of an independent fair sign followed by its negative, with a last fair sign if necessary. The proof included both endpoints. $`\square`$

## 5. Additional consequence for the next eigenvalue

This section is a paper corollary, independent of the formal verification of the theorem. Order eigenvalues with multiplicities. For $`n\ge4`$,
```math
\lambda_2(\Sigma_n)=2p-2pq(2p-1).
\qquad\text{(4)}
```
In fact the largest eigenvalue is simple for $`1/2<p<1`$ and every $`n\ge2`$.

For each odd $`r<n`$, columns $`r,r+1`$ of $`K`$ agree outside those two positions. This is Proposition 3.1 of Markaryan and Rosenberger, and we include a short proof. For earlier rows this follows by the even-state sign argument at $`S_{r-1}`$. For later rows use (3) with $`i=r+1`$ even. Thus $`e_r-e_{r+1}`$ is a $`K`$-eigenvector with eigenvalue
```math
1-K_{r,r+1}=1-\mathbb E b(S_{r-1})
=2p\Pr(S_{r-1}\ne0).
```
For $`r=3`$ the probability is $`q`$.

To see that the second pair attains the maximum on $`(e_1-e_2)^\perp`$, first observe that $`w_{12}=p`$ when $`n\ge3`$, since $`f_1=q`$, and $`w_{12}=1`$ for $`n=2`$. For each complete pair $`r,r+1`$ with $`r\ge3`$ odd, both singleton weights equal $`1-K_{r,r+1}`$ by §3. The probability of hitting zero from the preceding odd time is at most $`p`$, so both weights are at least $`2pq`$. If the last index $`n\ge3`$ is unpaired, $`S_{n-2}`$ is odd and $`b(S_{n-2})\le q`$, hence $`w_{nn}\ge p\ge2pq`$.

For $`z_1=z_2`$ the interval $`[1,2]`$ contributes at least $`2p(z_1^2+z_2^2)`$ to $`z^\top Kz`$. The singleton bounds give $`z^\top Kz\ge2pq\|z\|_2^2`$ on that whole orthogonal complement. This proves simplicity in the interior by (1). For $`n\ge4`$ the contrast $`e_3-e_4`$ attains the latter bound, proving (4) by symmetry and invariance of the complement. $`\square`$
