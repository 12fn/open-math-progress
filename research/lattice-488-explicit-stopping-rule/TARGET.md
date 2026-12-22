## 9. Exponential convergence of the square–octagon pressure bracket

**Target.** Give independent sets weight $\lambda^{|S|}$ and let $b_w(\lambda)=\lim_{m\to\infty}m^{-1}\log Z_m(w,\lambda)$ on the base cylinder. For each $`0<\Lambda<4`$ exhibit computable $C,c>0$ such that for every $0\le\lambda\le\Lambda$ and even $w\ge4$, the infinite-volume log growth per vertex lies in
```math
\left[\frac{b_{w+2}-b_w}{8},\ \frac{b_{w+2}}{4(w+2)}\right]
\quad\text{of width at most } C e^{-cw}.
```
At activity one $b_w=\log\rho(B_w)$. [Weitz](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf) provides the underlying correlation decay, [Pavlov](https://arxiv.org/abs/1011.1983) treats hard-square strips, and [recent certificates](https://doi.org/10.5281/zenodo.24873471) address mixing on Archimedean lattices. Novelty is least certain here. The useful deliverable is a fully explicit stopping estimate for this periodic ratio.

**Why it extends.** [Base §§1–3](../../sweeps/lattice-488-independent-set/proof.md) reduce everything to even moments and two cylinder pressures. Integration in activity bypasses direct comparison of radically different partition functions.

1. Split vertical state weights equally between adjacent transfers so the matrix stays symmetric. Count horizontal choices with the activity included. Reprove the trace inequalities with the free ends and the factor four per grid point.
2. Match neighborhoods to radius $\lfloor(w-2)/2\rfloor$ on the cylinder and plane away from the ends. Use a degree-three tree recurrence with at most two forward children to extract explicit marginal decay constants depending on $\Lambda$. Control the two ends before passing to infinite length.
3. Integrate occupancy divided by activity from zero. Near zero use the vacancy probability of the closed neighborhood, equal to occupancy divided by activity, or split the integral and use the trivial bound one on a shrinking initial interval. Bound $|b_w-4w\log\eta(\lambda)|$ by $O(w e^{-c_0w})$ with explicit constants. Absorb $w$ by reducing the exponent.

**Counts as success only if** both sides of the actual ratio bracket have explicit uniform error control, including small widths and activity zero. Before investing in numerics check for a direct published corollary with these constants. Another pair of widths adds little.

<a id="target-10"></a>

