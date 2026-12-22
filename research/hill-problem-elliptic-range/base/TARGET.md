## 1. All local Hill symmetry types

**Target.** In the [base notation, §§1–4](../../grinds/hill-all-q4n/proof.md), take any height in $L=[.4145,.4355]$ where **either** principal rotation equals reduced $p/q$, $q>2$, and the other rotation times $q$ is nonintegral. Prove two distinct analytic local families, collision-free and nonplanar off zero, with least physical periods tending to $qT(h)$. Write P for an apex limit, C for a collision limit and 1,3 for orthogonal crossings of $y=0,x=0$ with nonzero velocities. Require the following pairs of hits.

| $q$ | Family A | Family B | Separation |
|---|---|---|---|
| odd | P1 → C1 | P3 → C3 | half a period |
| $2\bmod4$ | P1 → C3 | P3 → C1 | quarter |
| $0\bmod4$ | P1 → P3 | C1 → C3 | quarter |

For odd $`q`$ exclude the second vertical reflection on each orbit. Also show **each integer $`q\ge511`$** occurs for the first rotation in $(.12,.13)$ and 510 fails there. This is a local version of [Aydin–Batkhin §2.4.2](https://arxiv.org/pdf/2410.21245#page=12), using the geometric planes in the preceding paragraph. The printed $`\rho_2`$ fixes $`z=0`$ and cannot describe an apex hit. The [Moser study](https://arxiv.org/abs/2512.03849) and [lunar network paper](https://arxiv.org/abs/2610.25042) did not yield a general proof in this screen. This would turn the observed parity pattern into a theorem on a full height band. Simultaneous resonances, other heights and the exceptional low covers remain separate.

1. Reuse the [collision projection lead](../../grinds/hill-all-q4n/base/ESCALATION.md) on **both** spectral planes. Replace $\sigma$ by $\tau$ in the slope computation. [Probe](probes.py) using the stored interpolation data gives enclosing intervals $(-3.32,-3.25),(2.17,2.30),(-1.98,-1.93),(1.28,1.36)$ for the two M then two N lines. Check them against the original ODE enclosures and the normal-velocity exclusions in §7.
2. Let $M$ be the apex return derivative, $F$ the first transfer, $R_P,R_C$ the actions of the same reverser. For $R_P x=x$ and $A=FM^m$, verify $R_C A x=A M^{-(2m+1)}x$. Shoot into the $\delta$ eigenspace of $R_C$. The defect is $A(I-\delta M^{-(2m+1)})x$. Use $(2m+1,\delta)=(q,+1)$ for odd $q$ and $(q/2,-1)$ for $q=4m+2$. On each moving spectral line the defect should have a simple zero at the selected rotation, from the nonzero height derivative, with complementary image from the other line. Divide by amplitude and apply the implicit function theorem. Reuse the same-section Chebyshev calculation for $4\mid q$.
3. Reflect to close, exclude shorter iterates by primitivity and check all C passages. For odd $q$ use the projected regular $q$-gon of first variations at P to get a noncollinear triangle, then a C hit off its limiting horizontal plane. A second reflection would force a half shift by Z, impossible for an odd number of P hits. For existence, [the integer screen](probes.log) found only 450 and 510 uncovered from 393 through 7,999,999. Neither has a coprime candidate. Above that range use $\varphi(q)\ge q^{5/6}/3$ and $`2^{\omega(q)}<3q^{1/3}`$ by retaining primes 2,3,5,7 in the cubed bound. Then $\varphi(q)/100-2^{\omega(q)}>2\lceil q^{2/3}/100\rceil$, the existing curvature allowance.

**Counts as success only if** both spectral choices pass the three parity cases with the geometric and least-period conclusions and the all-denominator cutoff. The [checkpoint](../../grinds/hill-all-q4n/CHECKPOINT.md) identifies the double resonance as a rank loss. Keep the exclusion explicit.

<a id="prophet"></a>

