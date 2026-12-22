## 2. Local Hill families across the positive height axis

**Target.** Use the [base Hamiltonian and sections, §§1–3](../../grinds/hill-all-symmetry-types/proof.md). On every compact interval $J\subset(0,\infty)$ of upper vertical apex heights, cut the two stability-index branches into their simple elliptic arcs. For an index $\lambda\in(-1,1)$ write $u=\arccos(\lambda)/(2\pi)$. Prove there is a finite set $E_J$ independent of the denominator such that, outside it, each reduced $u=p/q$, $q>2$, with **no companion multiplier whose qth power is one**, gives two distinct analytic germs in regularized sections. Require collision-free, nonplanar orbits of least periods tending to $qT(h)$ and the following normal crossings with nonzero velocities. P and C mean limits at apex and collision. Subscripts 1 and 3 refer to $y=0$ and $x=0$.

| Denominator | First family | Second family | Elapsed fraction of least period |
|---|---|---|---|
| odd | P1 → C1 | P3 → C3 | 1/2, each lacking the other vertical reflection |
| 2 modulo 4 | P1 → C3 | P3 → C1 | 1/4 |
| 0 modulo 4 | P1 → P3 | C1 → C3 | 1/4 |

Moreover prove that the number of qualifying **height–index pairs** for each $q$ is
```math
\varphi(q)\sum_{\text{elliptic arcs in }J}\operatorname{Var}(u)+O_J(q^{2/3}+2^{\omega(q)}),
```
where $\omega$ counts distinct prime factors. Thus every interval of positive rotation variation supplies every sufficiently large denominator. This allows finitely many slope or tangency exceptions and a denominator-dependent simultaneous-resonance exclusion. It claims neither global continuation nor an exhaustive classification of asymmetric germs.

**Why it can work.** The [original lead](../../grinds/hill-all-symmetry-types/base/base/ESCALATION.md) was invertibility of the collision position projection. The new proof uses only finitely many tests on the one-passage matrix. The certified band witnesses strict signs for **both** spectral roots. It can certify nonidentity of analytic products even where the two elliptic labels cease to exist. The [numerical probe](limits.log) finds indices about $(-1.3034,0.9676)$ at $h=0.8$ and a complex pair at $1.5$. Assuming two rotations everywhere would fail.

1. Write the transfer ODE in the base variable $\phi$ on the fixed interval $[0,\pi/2]$. Its speed stays positive for every $h>0$. Form analytic tests for the discriminant, $\lambda=\pm1$, $\lambda'=0$, vanishing first-row off-diagonals at P and C, zero collision slopes and the P slopes $\pm2h$. Clear denominators and multiply over the two roots using the quadratic equation. Use [§4](../../grinds/hill-all-symmetry-types/proof.md) to show these products are nonzero somewhere. Include the curvature numerator $u_1'u_2''-u_2'u_1''$ by clearing the powers of $1-\lambda_i^2$ and squaring. Partition the symbolic checks by test.
2. Keep the resonant-plane shooting column of §5. For the companion, a vector satisfying both linear endpoint conditions obeys $U^d x=\delta x$ by (9), with $d=q,\delta=1$ for odd $q$ and $d=q/2,\delta=-1$ otherwise. This forces $U^q x=x$ even for a hyperbolic companion. Recheck the implicit-function argument, all C hits, the rescaled P polygon and physical minimality in §§6–7.
3. Split at the finitely many exceptional points. Each simultaneous elliptic arc in rotation coordinates is monotone and strictly convex or concave, of bounded length even at its ends. After dilation by $q$, count consecutive primitive chord directions. At most $O(R^2)$ are shorter than $R$ and at most $O_J(q/R)$ are longer. Take $R=q^{1/3}$. Count reduced numerators on each monotone interval by inclusion–exclusion. Keep multiplicity at distinct heights.

**Openness and value.** [Aydin–Batkhin §2.4.2](https://arxiv.org/pdf/2410.21245#page=12) explicitly pose the vertical symmetry problem. I use their preceding geometric planes because the odd-case labels in the conjecture differ. [Joung, Koh and van Koert §4.7](https://arxiv.org/pdf/2512.03849v3#page=32) report numerical period tripling. See also the [lunar network study](https://arxiv.org/abs/2610.25042) and [review of overlapping cases](../../novelty/prepub-fields52/NOVELTY.md). I found no all-band count. The specialist gain is a quantitative local theorem on the family, beyond the standard reversible shooting argument.

**Counts as success only if** the exceptional set is proved locally finite independently of $q$, both families have the stated physical geometry, and the asymptotic includes the companion exclusions on every compact interval. Another certified band does not qualify.

<a id="bell"></a>

