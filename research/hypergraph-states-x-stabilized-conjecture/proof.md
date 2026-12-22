# Closest products for X-stabilized complete hypergraphs

## Statement and attribution

Jan Nöller, Otfried Gühne and Mariami Gachechiladze, [*Symmetric hypergraph states: Entanglement quantification and robust Bell nonlocality*, arXiv:2302.01695v2](https://arxiv.org/pdf/2302.01695#page=10), p. 10, conjecture the following (verbatim statement and displayed formulas, with typesetting normalized).

> We conjecture that the geometric entanglement measure of $`(2^{r-1}+1)`$-uniform complete hypergraph states which are stabilized by local Pauli-X satisfies the lower bound
> ```math
> \frac34-\lambda_N-\lambda_N^2\le E_G(|H_N^{2^{r-1}+1}\rangle)\qquad\text{(28)}
> 
> ```
> with
> ```math
> \lambda_N:=\frac{2}{2^r}\sum_{\substack{j=1\\j\ \mathrm{odd}}}^{2^r-1}
> \mathrm{sgn}\,\left(\cos\left(\frac{\pi j}{2^r}\right)\right)
> \frac{\cos^N(\frac\pi4-\frac{\pi j}{2^r})}{|\cos(\frac{2\pi j}{2^r})|}.\qquad\text{(29)}
> 
> ```

We use the positive X eigenvalue of Lemma 5 and the fully separable measure of Eq. (6). Their Proposition 1 and Theorem 1 already give the X results for uniformities three and five. The Y extension discussed on p. 11 and illustrated in Fig. 3A is a separate question. Their Appendix A.3 already uses the odd-frequency transform. The X criterion and admissible lengths are due to [Lyons et al., Lemma 2 and Theorem 3(i)](https://arxiv.org/pdf/1609.01306#page=6) (their Ref. [34]). The supplied scout notes (unpublished note) proposed a Hadamard coefficient comparison, the nine-uniform endpoint formula and a finite-prefix plus Stirling strategy. Here a matching argument, an elementary moment inequality and cancellation give a uniform proof with no numerical base interval.

**Theorem.** Let $`r\ge4`$ be an integer, $`D=2^r`$, $`h=D/2`$, $`k=h+1`$ and $`N=D\ell+h`$, $`\ell\ge1`$ an integer. Put
```math
a_j=\pi j/D,\quad w_j=\frac4{D\sin(2a_j)},\quad b_j=w_j\cos^N a_j,
\qquad J=\{1,3,\ldots,h-1\}.
```
Then with $`\Delta=\sum_{j\in J}(-1)^{(j-1)/2} b_j`$,
```math
\boxed{E_G(|H_N^k\rangle)=1-(1/2+\Delta)^2,\qquad 0<\Delta<\lambda_N.}
```
A maximizing product is $`|+\rangle^{\otimes N}`$ for even $`\ell`$ and $`|-\rangle^{\otimes N}`$ for odd $`\ell`$, where $`|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt2`$. Thus (28) holds strictly. In particular for **every nine-uniform X length** $`N=16\ell+8`$,
```math
\Delta=b_1-b_3+b_5-b_7,\qquad \lambda_N=b_1+b_3-b_5-b_7 .
```
The proof is for arbitrary normalized complex factors. It does not require a symmetry theorem about the maximizer.

## 1. Signs and admissibility

By the source’s Eq. (1), a computational string of weight $`t`$ has amplitude $`2^{-N/2}s(t)`$ with $`s(t)=(-1)^{\binom{t}{h+1}}`$, by counting the edges on ones. Over $`\mathbb F_2`$, factoring $`(1+z)^t`$ into $`1+z^{2^i}`$ for the set bits of $`t`$ shows that the sign is negative just on residues $`h+1,h+3,\ldots,D-1`$ modulo $`D`$.

For $`N\ge k`$, global X invariance means $`s(t)=s(N-t)`$ for all $`0\le t\le N`$. Reflecting $`h+1`$ shows $`N`$ is even and at least $`2(h+1)`$, so the full period is tested. Among the negative residues only $`h+1`$ has positive predecessor two steps back and only $`D-1`$ has positive successor two steps ahead. Reflection must exchange them, forcing $`N\equiv h\pmod D`$, which conversely preserves the negative set. The edgeless convention $`N=h`$ would give a product and is excluded by $`N\ge k`$.

## 2. The coefficients in the X basis

Write $`\zeta=e^{2\pi i/D}`$. The even-weight part of the sign function is $`(1+(-1)^t)/2`$. The odd-weight part has Fourier coefficients zero at even frequencies by anti-periodicity under translation by $`h`$. At odd $`j`$ its coefficient is
```math
\frac2D\sum_{m=0}^{D/4-1}\zeta^{-j(2m+1)}
=\frac4D\frac{\zeta^{-j}}{1-\zeta^{-2j}}
=\frac{-2i}{D\sin(2a_j)}.
```
This expansion follows by summing a geometric series, with inversion by root-of-unity orthogonality. Each frequency $`\zeta^{jt}`$ contributes the tensor power of $`(|0\rangle+\zeta^j|1\rangle)/\sqrt2=e^{ia_j}(\cos a_j|+\rangle-i\sin a_j|-\rangle)`$. The even-weight part contributes $`(|+\rangle^{\otimes N}+|-\rangle^{\otimes N})/2`$.

Let $`C_m`$ be the coefficient of **one** X string with $`m`$ minuses. Odd $`m`$ vanish by X symmetry. For even $`m=2v`$, write $`N-m=2u`$, so $`n=N/2=u+v`$. Pair conjugate frequencies $`j,D-j`$, using $`e^{iNa_j}=(-1)^\ell i^j`$ for odd $`j`$. We obtain
```math
C_{2v}=\tfrac12(\mathbf1_{v=0}+\mathbf1_{u=0})
+(-1)^{\ell+v}\sum_{j\in J}(-1)^{(j-1)/2}w_j
(\cos a_j)^{2u}(\sin a_j)^{2v}.\qquad\text{(1)}
```
In particular $`C_0=1/2+(-1)^\ell\Delta`$ and $`C_N=1/2-(-1)^\ell\Delta`$, since $`N/2`$ is even and $`j\mapsto h-j`$ reverses the alternating sign.

To compare with (29), let $`q=D/4`$. Pair its indices $`q-j,q+j`$ for odd $`0<j<q`$, then $`3q-j,3q+j`$ for those same $`j`$. The denominators in all four terms are $`\sin(2a_j)`$. The signs of the first two terms are positive and those of the last two are negative. Their cosine powers are respectively $`\cos^N a_j`$ and $`\sin^N a_j`$, since $`N`$ is even. Thus the two pairs contribute $`b_j`$ and $`-b_{h-j}`$. Hence
```math
\lambda_N=\sum_{j<q,\ j\in J}(b_j-b_{h-j}),\qquad
\Delta=\sum_{j<q,\ j\in J}(-1)^{(j-1)/2}(b_j-b_{h-j}).
```
The differences are strictly positive and strictly decreasing in this order. Indeed, $`w_j`$ decreases there, as does $`\cos^N a_j-\sin^N a_j>0`$. Pairing consecutive terms gives $`\Delta>0`$, and the term $`j=3`$ gives strict inequality with $`\lambda_N`$.

## 3. A uniform moment comparison

Let $`P_n=\prod_{j=1}^n(2j-1)`$, with $`P_0=1`$. For positive integers $`u,v`$ and $`x,y\ge0`$, $`x+y=1`$, we claim
```math
x^u y^v\le\frac34\frac{P_uP_v}{P_{u+v}}.\qquad\text{(2)}
```
For $`n=u+v`$, the maximum on the left occurs at $`(u/n,v/n)`$ by differentiation (or weighted AM–GM). Multiplying that maximum by $`P_n/(P_uP_v)`$ gives $`H_n/(H_u H_v)`$ with $`H_t=P_t/t^t`$. The consecutive ratio
```math
Q(t)=(2t+1)t^t/(t+1)^{t+1}
```
decreases for real $`t>0`$. Its logarithmic derivative is $`2/(2t+1)-\log(1+1/t)\le0`$, since the convex function $`1/s`$ has integral over $`[t,t+1]`$ at least its midpoint value. Thus increasing $`u`$ multiplies the ratio of H's by $`Q(n)/Q(u)\le1`$, and likewise for $`v`$. Its largest value is attained at $`u=v=1`$, giving $`3/4`$.

For $`u,v>0`$, the unsigned summands in (1) are
```math
T_j=\frac2D\cos^{2u-1}a_j\sin^{2v-1}a_j .
```
They form a unimodal sequence, since the derivative of the log as a function of the angle is $`(2v-1)\cot a-(2u-1)\tan a`$, strictly decreasing. An alternating sum of such nonnegative terms has modulus at most their maximum. Indeed, integrate the alternating sum of the indicators $`\mathbf1_{T_j>t}`$ from zero to that maximum. At each height the active indices are consecutive in the sequence, so the integrand has modulus at most one.

Now $`w_j\le w_1\le1/(4\sin(\pi/8))<2/3`$. The middle inequality follows from the decrease of $`\sin z/z`$ on $`(0,\pi/2]`$ by concavity, with $`2\pi/D\le\pi/8`$. For the last use $`\sin^2(\pi/8)=(2-\sqrt2)/4>9/64`$. Apply (2) with $`x=\cos^2 a_j`$, $`y=\sin^2 a_j`$. Since $`T_j=w_j x^u y^v`$ and $`(2/3)(3/4)=1/2`$,
```math
|C_{2v}|\le\max_j T_j<\tfrac12\frac{P_uP_v}{P_n}\quad(u,v>0).\qquad\text{(3)}
```
For nine alone one can skip unimodality. The sum is $`(T_1-T_7)-(T_3-T_5)`$. Both differences have the same weak sign by comparison of $`u,v`$, so its modulus is bounded by the largest term.

## 4. From a coefficient comparison to a product maximum

Put $`M=1/2+\Delta`$. Equations (1) and (3) give $`|C_{2v}|\le M P_uP_v/P_n`$ also at the endpoints. Choose a uniformly random perfect matching on the $`2n`$ sites. There are $`P_n`$ such matchings by choosing the partner of a distinguished vertex and recursing. For a fixed string the probability that every pair has identical labels is zero at odd weight, and $`P_uP_v/P_n`$ at even weight, by matching each label class separately.

For a product bra with X coordinates $`(z_i,t_i)`$ on site $`i`$ take absolute values term by term and apply this comparison. Summing first over strings constant on each matched pair bounds the overlap modulus by
```math
M\,\mathbb E\prod_{\{i,j\}\ \mathrm{matched}}
(|z_i||z_j|+|t_i||t_j|)\le M
```
by Cauchy–Schwarz and normalization. The larger endpoint coefficient is positive and achieves $`M`$, proving the assertion by Eq. (6). This also gives $`E_G\to3/4`$ at fixed $`r`$ as each of the finitely many cosine powers vanishes.
