## 4. Algebraic equilibrium count for different power laws

**Target.** Use the [base isotropic coordinates](../../grinds/physical-equilibria-count/proof.md), nonzero $m_i,a_i,b_i$, with the $a_i$ pairwise distinct and the $b_i$ pairwise distinct. Take arbitrary reduced rationals $e_i=p_i/q_i>1$ and $Q=\prod_i q_i$. For every $n\ge1$ count all complex tuples with $r_i\ne0$ satisfying
```math
r_i^{q_i}=(z-a_i)(w-b_i),\qquad
(z,w)=\sum_i m_i r_i^{-p_i}(z-a_i,w-b_i).
```
Prove finite scheme length
```math
\boxed{Q\left[1+\left(\sum_i e_i\right)^2-\sum_i(e_i-1)^2\right]}
```
and generic simplicity. This counts all branches of powers of **squared** distance. Setting every $e_i=3/2$ recovers the grind. The value to algebraic geometers is a physical degree and a continuation path count across different interactions, even with dependent coefficients. [Zhou, Theorem 5.2](https://arxiv.org/pdf/2611.33570#page=12) and [Chandler, Theorem 4](https://zenodo.org/records/24700004) concern finiteness. [Recent Riesz work](https://arxiv.org/abs/2612.22234) studies real equilibria in a different setting. No mixed-exponent degree surfaced.

1. Normalize the two simultaneous covers $u_i^{q_i}=z-a_i$, $v_i^{q_i}=w-b_i$. Show degree $Q$ by successive fresh branch valuations. For $l=\operatorname{lcm}_i q_i$, prove there are $Q/l$ places over infinity with ramification $l$ and $Q/q_i$ over site $i$ with ramification $q_i$. On the open set $r_i=u_iv_i$ gives a free cover of rank $Q$. Normalization matters at infinity for unequal denominators.
2. Put $s_i=e_i-1$, $S=\sum s_i$, $E=\sum e_i$. From pole orders derive bidegrees $Q(1+S,E)$ and $Q(E,1+S)$. At distinct finite branch indices $i,j$ aim for the local ideal $(u_i^{p_i-q_i},v_j^{p_j-q_j})$. At infinity opposite $j$, with local parameter $t$ at infinity, aim for $(t^{l e_j},v_j^{p_j-q_j})$. Check the coefficient matrix modulo the maximal ideal in both cases. The different powers of the two local parameters should make its determinant a unit.
3. Exclude same-site, single-site and remaining infinity cases and rule out a common curve by projectivity. Subtract $Q^2\sum_{i\ne j}s_i s_j$ and $2Q^2\sum_i e_i s_i$ from the product intersection before dividing by $Q$. Adapt the translation/separability proof in §5. [Modular trials](degrees.py) at prime 32003 gave 15, 24, 33, 58, 52 respectively for $(2,2),(3/2,2),(4/3,2),(3/2,5/2),(4/3,3/2)$ at two fixed sites. Run more coprime and noncoprime denominator pairs in parallel.

**Counts as success only if** the multiplicity formula holds under the stated nonvanishing assumptions, including special masses, and generic simplicity is proved. A generic root count at a common exponent would leave the main question open.

<a id="steiner"></a>

