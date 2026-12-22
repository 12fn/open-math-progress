## 2. Spatial Hill resonances

**Target.** On the upper vertical collision orbit find an open interval of rotation numbers about $1/8$ such that for every sufficiently large $q=4n$ there exists a reduced $p/q$ in it with two distinct analytic local branches of collision-free spatial orbits. Their least periods tend to $q$ times the primitive vertical period at the crossing. Both orthogonal vertical-plane hits, a quarter period apart, tend to the apex on one branch and to the origin on the other. Use the geometric reversers $\rho_1,\rho_3$ as in the [base clarification](../../sweeps/hill-q8-branch/README.md). The full [Aydin–Batkhin conjecture, §2.4.2](https://arxiv.org/pdf/2410.21245#page=12) ranges further. The [citation trail](https://api.openalex.org/works?filter=cites:W4408397657) includes work on regularization and other orbit families. I found no such period theorem. It would replace an isolated crossing by a whole arithmetic family with controlled geometry.

**Why it extends.** The [shooting argument, §§3–6](../../sweeps/hill-q8-branch/proof.md) needs a simple zero, the other mode off resonance, and invertible position projection at collision. These are local tests. The iteration count enters through a Chebyshev polynomial.

1. Put $x=\arccos\sigma/(2\pi)$ and $y=\arccos\tau/(2\pi)$ for the two indices. Enclose $`0.2<dy/dx<0.4`$ on a neighborhood and preserve the nonzero projection and velocity tests in all four section directions. The [floating probe](probes.py) at $\Gamma=4.52116822745$ gave about 0.25819 at three step sizes. Reuse the interval transfer derivatives to certify it.
2. Find $p,p+2$ in the scaled interval, both coprime to $q$. Inclusion–exclusion removes one class modulo 2 and two per odd prime divisor. Call these numbers $\nu_r$, and let $\omega(q)$ count distinct prime divisors. Compare the main term $`q\,|I|\prod_{r\mid q}(1-\nu_r/r)`$, over distinct primes, to the $3^{\omega(q)}$ error, shrinking $I$ first. The two values of $qy$ differ by strictly between 0.4 and 0.8. At least one is nonintegral.
3. Replace $2D^2-I$ by $T_n(D)$ in each projected derivative, using reversibility. At the selected crossing $T_n(\sigma)=\cos(\pi p/2)=0$ simply and $T_n(\tau)\ne0$. Repeat the divided shooting and clearance arguments. Exclude each proper divisor of $q$ by differentiating the return relation along a hypothetical sequence of shorter periods. The primitive resonant eigenvalue is essential here.

**Counts as success only if** both families, clearance, distinctness and least period follow for every sufficiently large multiple of four, with a certified interval. Amplitude neighborhoods may depend on $q$. This would not prove the statement for every numerator, a global continuation, or stability.

<a id="target-3"></a>

