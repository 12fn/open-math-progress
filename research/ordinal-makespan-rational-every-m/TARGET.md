## 5. Compute one exactly optimal ordinal schedule for every machine count

**Target.** Give a terminating algorithm $`A(m,j)\in\{1,\ldots,m\}`$ assigning rank $j$ to a machine. For each $m$ this one infinite word must attain the infimum $R_m$ of worst-case makespan divided by the true offline optimum, over deterministic words for all nonzero finite nonincreasing lists of nonnegative sizes. Neither sizes nor tie information are revealed. No periodicity or rationality assumption is part of the question.

**Source.** [Liu, Sidney and van Vliet, §5, pp. 231–232](https://repub.eur.nl/pub/71567/1-s2.0-0167637795000585-main.pdf#page=9) ask for a “generic” algorithm that “achieves the best possible worst case performance ratio for each m.” The [ordinal-all-m referee](../../grinds/ordinal-all-m/audit-opus/AUDIT.md) calls this “the actual open question, an exactly optimal generic algorithm.”

**Foothold.** [ordinal-all-m §§6–7](../../grinds/ordinal-all-m/proof.md) give a rational lower bound $B_{m,K}$ within $m/(K+1)$ of $R_m$. For a prefix loading machine $i$ by $A_i(p)$ on a unit-packable test $p$, the cap on its asymptotic share at ratio $r$ is
```math
U_i(r)=\min_{p:\,\sum p_j<m}\frac{r-A_i(p)}{m-\sum p_j}.
```
Only vertices with at most $m$ positive size levels are needed. [The four- and five-machine certificates](../../grinds/ordinal-all-m/base/README.md) force earlier picks using later packings, attaining $49/34$ and $73/50$ respectively.

**Obstacle.** The approximation computes the value to any tolerance. It provides no decision procedure for which letter extends to an optimal word when two prefix bounds converge to the same limit. Focus on the critical case $\sum U_i=1$. For each tight test derive integer deadlines by filling its residual space with equal tiny jobs. Combine deadlines from different tests by conservation of total picks. The missing theorem is that finitely many such inequalities decide extension, or that undecided prefixes admit a computable common continuation. Matching consecutive horizon values cannot establish that.

**Success rule and fallback.** Prove termination on every $(m,j)$ and optimality against all finite lists, or prove that no such computable selector exists. For **partial credit**, certify the exact $R_6$ with an infinite word, a tail proof against actual packings, and a matching lower certificate covering every word. A search bound on a finite horizon alone fails this test.

**Prior work.** [Epstein, §5 and Table 1](https://arxiv.org/pdf/2210.07639#page=16) gives one-solution lower bounds. [Feige and Huang, §3.4](https://arxiv.org/pdf/2211.13951#page=26) use related picking constraints for a different benchmark. The [2026 cardinality paper](https://doi.org/10.1016/j.dam.2026.03.005) adds a constraint. No exact generic algorithm surfaced. [Left to Solve makespan search](https://lefttosolve.com/api/problems?q=makespan) and [Epstein probe](https://lefttosolve.com/api/desk/board?problem=arxiv-2210.07639).

<a id="rings"></a>

