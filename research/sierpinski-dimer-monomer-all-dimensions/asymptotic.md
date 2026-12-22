# Size of a stage-one minor in high dimension

With the notation of [proof.md, §§1–4](proof.md), there is a uniform limit
```math
\lim_{N\to\infty}\ \max_{0\le k\le N-2}
\left|N^2\left(1-\frac{b_k b_{k+2}}{b_{k+1}^2}\right)-\frac13\right|=0 .
```
This consequence of the moment representation explains the scale of the finite estimates. Its proof is independent of the interval computation. It does not supply a numerical threshold.

**One-site limits.** Uniformity below is over all choices of $k$. There are just two values of $\delta$ and two rest-site types. As $a\to0$, $Na^2\to1/2$ and $g(h)\to e^{-3h^2/4}$ by the formula with $\mathcal L$ in §6. Extend all the densities by zero below their left endpoint. The bound $g\le e^{-h^2/2+0.13|h|}$, $|u|\le2|h|$ and $|x|\le2+|h|$ justify dominated convergence, also with any fixed polynomial factors in $h,u$. Thus $h$ under $\nu$ and under either $\mu_j$ converges in moments to a centred Gaussian with variance $2/3$, and $u$ has the same limit jointly with $h$ since $u\to h$ pointwise. In particular $\ell\to2/3,\ ar\to1/2$ and $N\lambda/r\to2/3$.

Under both rest laws $m_i=O(a^2)$. Indeed $R_g$ in §6 stays bounded by its integration-by-parts formula. The tilt correction $R_p-R_g$ stays bounded since $|t|\le1$ and the moments of $u$ are bounded. Multiplication by $1-a+2ah$ contributes the bounded scaled term $2\int p h u$. Replacing this factor by its absolute value changes the integral before scaling by at most an exponentially small quantity, as $`x<0`$ requires $`h<-(1-a)/(2a)`$. Also
```math
s_i=(2/3+o(1))a^2,\qquad
\mathbb E |t_i|^j=O(a^j)\quad(j\ge1).
```
Consequently $S=\sum t_i$ has bounded mean $m_N$ and variance tending to $1/3$. Its fourth moment is uniformly bounded by expanding the fourth power of the centred sum, using independence, $\sum \mathbb E|t_i-m_i|^4=O(Na^4)$ and bounded total variance.

**Main terms.** The errors in (5) tend to zero. To see this directly, retain just the all-site tilt bound of §4 and drop every $K$ factor. Each minus density costs $O(e^{-1/(2a)})$ in mass since multiplying the dominating Gaussian bound by $e^{-h}$ preserves integrability. The sum over choices at rest sites is majorized by $(1+O(e^{-1/(2a)}))^{N-2}$ with constant term one. More explicitly, the part with at least one rest minus is bounded by $(1+C e^{-1/(2a)})^{N-2}-1$ before the distinguished factors. A distinguished insertion costs at worst $O(a^{-2})$ in addition to its sign mass bound, from the formula for $F$. A minus on either distinguished site alone still gives the exponential factor. The all-plus marked-sign error is bounded by the Gaussian tail for $`x<0`$ times $O(N a^{-4})$. All these bounds vanish.

In the independent $L^2$ space of §3 we have
```math
C=1+o_{L^2}(1),\quad E=o_{L^2}(1),\quad
A=-S+o_{L^2}(1),\quad B=1+o_{L^2}(1).
```
In the table $J,V,U$ can all be taken bounded, $e_j=O(a^j)$, $s'_j\le f_j=O(a^{j-1})$. For $A+S$, the constant coefficient of $S$ is $\sum m_i$ and each singleton coefficient is one. They cancel the first-order constant and the leading singleton term of $A$, respectively, since $\mathbb E_\nu F=0$ and $\mathbb E_\nu Ft=1$. The corresponding bounds become $K_0 f_2$ and $Hs'_2+K_1 f_3$ with the higher-degree bound unchanged. This proves all four estimates.

Since $W\le1$, (5) and Cauchy–Schwarz now give
```math
Z=\mathbb E W+o(1),\quad H_1=-\mathbb E WS+o(1),\quad
H_2=\mathbb E W(S^2-1)+o(1).
```

**The tilted variance.** We have $\sum t_i^2\to1/3$ in probability by its expectation and the variance bound $\sum\mathbb E t_i^4=o(1)$. Also $\sum t_i^4\to0$ in probability. Thus $\max |t_i|\to0$ in probability, and
```math
\log W+S^2/2
=-\tfrac12\sum_{i<j}t_i^2t_j^2+o_{\mathbb P}(1)
\ \longrightarrow\ -1/36
```
in probability. Indeed the cubic remainders for $\log(1-z)+z$ on $|z|\le1/2$ sum to at most a constant times $\max |t_i|^2(\sum t_i^2)^2$ on an event of probability tending to one. Use $`\sum_{i<j}t_i^2t_j^2=((\sum t_i^2)^2-\sum t_i^4)/2`$. It follows that $W-e^{-1/36}e^{-S^2/2}\to0$ in $L^2$ by boundedness. The fourth moment bound permits this replacement in all three expectations.

For $j=0,1,2$ the function $s^j e^{-s^2/2}$ has bounded third derivative. Replace each $t_i$ independently by a Gaussian with the same mean and variance. Taylor expansion through order two conditional on the other summands shows that the change in each expectation is $O(Na^3)=o(1)$, since the third absolute moments of both kinds of summand are $O(a^3)$. The resulting sum has law $\mathcal N(m_N,\sigma_N^2)$ with $\sigma_N^2\to1/3$. Its average of $e^{-S^2/2}$ stays bounded away from zero because $m_N$ stays bounded. After weighting by $e^{-S^2/2}$ and normalizing, completing the square gives variance $\sigma_N^2/(1+\sigma_N^2)\to1/4$, regardless of the mean.

It follows that $H_1/Z$ stays bounded and $(H_1/Z)^2-H_2/Z\to1-1/4=3/4$. By (4), the scaled minor tends to $(2/3)^2(3/4)=1/3$. All errors were uniform. $\square$

