## 7. Y-stabilized hypergraph states

**Target.** Fix any $r\ge4$, $D=2^r$, $k=D/2+1$, $N=D\ell$, and let $M_N$ be the maximum absolute overlap of the normalized state with amplitudes $2^{-N/2}(-1)^{\binom{|x|}{k}}$ with arbitrary normalized complex product states. Determine the sharp leading term of $M_N-1/2$ as $\ell\to\infty$. With $a=\pi/D$, test
```math
M_N-1/2\sim N\left(\frac{4\tan a}{D\sin(2a)}\right)^2\cos^{2N}a.
```
The larger question is the [Y extension of (28)–(29), p. 11](https://arxiv.org/pdf/2302.01695#page=11) for **all** lengths and its exact optimum. [Citing papers](https://api.openalex.org/works?filter=cites:W4385651542) include stabilizer descriptions and reviews. I found no sharp Y rate. It would quantify how far the proposed exponential correction is from the true value.

**Why it extends.** The [X proof](../../sweeps/hypergraph-geometric-entanglement/proof.md) already handles all $r\ge4$. Its matching inequality loses the odd terms here, but the signed Fourier decomposition keeps the derivative that moves the maximizer.

1. Use the [symmetric product theorem](https://arxiv.org/abs/0905.4822). In the $X$ basis write one factor as $(|+\rangle+z|-\rangle)/\sqrt{1+|z|^2}$. Separate the two endpoint powers of weight $1/2$ from the finitely many odd Fourier powers of modulus coefficient $`2/(D|\sin(2\pi j/D)|)<1/2`$.
2. For fixed $D$ separate these directions on the Bloch sphere. Outside the endpoint neighborhoods bound the nearest odd peak plus exponentially small tails. Near each endpoint shrink the maximizing disk by comparing the normalization loss with the odd terms. Preserve complex phases. The endpoint correction vanishes at $z=0$ but its slope need not.
3. Bound the Hessian remainder on the shrinking disk. Balance slope magnitude $N[4\tan a/(D\sin(2a))]\cos^N a$ against $N|z|^2/4$. Check both endpoints and compare the resulting gain with the source's $\lambda_N$. The absolute direct binomial derivative divided by the predicted magnitude was within 0.005% of one at $(D,\ell)=(16,4),(32,8)$.

**Counts as success only if** matching upper and lower equivalents hold for every fixed $r\ge4$ with complex product optimization justified. A lower witness alone fails. Any all-length claim must separately handle the finite initial range for each $r$.

<a id="target-8"></a>

