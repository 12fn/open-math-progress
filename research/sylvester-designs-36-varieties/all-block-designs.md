# Repeated varieties and unequal replication never help

> **Status.** Found and written by an AI referee, then checked step by step by the coordinating AI session, by hand and with its own exact program (Sturm counts). The AI session that built this page checked every step again and wrote the program shipped here. A second AI referee (Claude) later rederived every step and proved the six inequalities with a separate program. No human has read it. Not in Lean.

[proof.md](proof.md) treats designs in which no block repeats a variety and every variety has 8 plots. Bailey and Cameron's conjecture allows all block designs with 36 varieties and 48 blocks of 6. This page removes the difference for A and D. It is not obvious that this is harmless. The same chapter of Bailey and Cameron lists "only binary incomplete-block designs can be optimal" and "replications as equal as possible" as folklore, not as theorems.

## Setting

There are 36 varieties and 48 blocks of 6 plots. A variety may occur more than once in a block, and the numbers of plots $`r_i`$ may differ. Let $`n_{ij}`$ be the number of plots with variety $`i`$ in block $`j`$, $`N=(n_{ij})`$, and

```math
L=6\,\mathrm{diag}(r_i)-NN^{T} .
```

Each row of $`L`$ sums to 0. Let $`\mu_1,\dots,\mu_{35}`$ be the other eigenvalues, which are nonnegative. Assume that the design is connected, so that they are positive. (Otherwise some differences between varieties cannot be estimated at all.) The average variance of a difference between two varieties is proportional to $`\sum1/\mu_i`$. Put

```math
A=\frac{35}{48\sum_i1/\mu_i} .
```

When all $`r_i=8`$ this is the harmonic mean of the canonical efficiency factors, as in `proof.md`, and the $`\mu_i`$ are the same. For every design, the average variance is $`\sigma^2/(4A)`$, where $`\sigma^2`$ is the variance of a plot.

**Theorem E.** If some block repeats a variety, or some $`r_i`$ differs from 8, then for every $`s\ge0`$

```math
\sum_i\frac1{s+\mu_i}\ >\ \frac{16}{s+39}+\frac{10}{s+42}+\frac9{s+44} .
```

The right side is the value of the Sylvester designs. By section 1 of `proof.md`, every such design is therefore strictly worse than a Sylvester design for A, for D and for every $`\Phi_p`$ with $`0\le p\le1`$.

**Consequence.** Theorem B of `proof.md` holds for **all** block designs with 36 varieties in 48 blocks of 6. This covers the ceiling $`A\le0.85492928453`$ and the description of a better design. The A- and D-parts of Conjecture 3.4.1 of Bailey and Cameron reduce to designs without repeats in a block and with 8 plots for each variety. **E-optimality is not covered.**

## Proof

The letter E in the theorem's name has nothing to do with E-optimality. Let $`T=\mathrm{tr}\,L`$ and $`m=T/35`$, the mean of the $`\mu_i`$.

**Two bounds.** First,

```math
\frac1{s+\mu}=\frac1{s+m}-\frac{\mu-m}{(s+m)^2}+\frac{(\mu-m)^2}{(s+m)^2(s+\mu)} .
```

Sum this over $`i`$. The middle terms cancel, and $`\sum(\mu_i-m)^2=\mathrm{tr}\,L^2-T^2/35`$. So if all $`\mu_i\le M`$, then

```math
\sum_i\frac1{s+\mu_i}\ \ge\ \frac{35}{s+m}+\frac{\mathrm{tr}\,L^2-T^2/35}{(s+m)^2(s+M)} .\qquad\text{(1)}
```

Second, let the largest eigenvalue be $`\mu\ge M>m`$. The other 34 have sum $`T-\mu`$. By convexity the sum is at least $`\frac1{s+\mu}+\frac{34^2}{34s+T-\mu}`$. This expression increases with $`\mu`$ for $`\mu>m`$, because then $`(T-\mu)/34<\mu`$. So

```math
\sum_i\frac1{s+\mu_i}\ \ge\ \frac1{s+M}+\frac{34^2}{34s+T-M} .\qquad\text{(2)}
```

**The trace.** We have $`T=6\cdot288-\sum n_{ij}^2`$. In each block $`\sum_in_{ij}^2`$ has the same parity as $`\sum_in_{ij}=6`$. It is at least 6, and equal to 6 exactly when the block repeats no variety. So $`T=1440`$ for binary designs, and $`T=1440-2j`$ with $`j\ge1`$ otherwise.

**Case 1: T ≤ 1436.** By convexity the sum is at least $`35^2/(35s+T)\ge35^2/(35s+1436)`$, which exceeds the Sylvester value.

**Case 2: T = 1438.** The diagonal of $`L`$ consists of 36 integers with sum 1438. Their squares sum to at least $`34\cdot40^2+2\cdot39^2=57442`$. The 630 concurrences of pairs are nonnegative integers with sum $`1438/2=719`$. Their squares sum to at least $`541+4\cdot89=897`$. Thus $`\mathrm{tr}\,L^2\ge57442+2\cdot897=59236`$. If all $`\mu_i\le60`$ use (1) with $`M=60`$, otherwise (2) with $`M=60`$.

**Case 3: binary, unequal replication.** Now $`L_{ii}=5r_i`$ and $`\sum(r_i-8)=0`$. The 630 concurrences sum to 720, so their squares sum to at least $`540+4\cdot90=900`$. Hence

```math
\mathrm{tr}\,L^2\ \ge\ 57600+25\sum_i(r_i-8)^2+1800 .
```

As $`NN^{T}`$ is positive semidefinite, $`\mu_i\le6\max r_i`$. Some $`r_i`$ is at least 9.

* If $`\max r_i=9`$, then $`\sum(r_i-8)^2\ge2`$, because some other variety has fewer than 8 plots. Use (1) with $`M=54`$.
* If $`\max r_i\ge10`$, then $`\sum(r_i-8)^2\ge2^2+2=6`$. If all $`\mu_i\le60`$ use (1) with $`M=60`$, otherwise (2) with $`M=60`$.

**The six inequalities.** What remains is that six explicit rational functions of $`s`$ are positive for all $`s\ge0`$:

| Case | Bound used | Margin at s = 0 |
|---|---|---|
| T at most 1436 | convexity | 0.000167 |
| T = 1438, eigenvalues at most 60 | (1) | 0.000508 |
| T = 1438, an eigenvalue of 60 or more | (2) | 0.00267 |
| binary, largest replication 9 | (1), M = 54 | 0.0000322 |
| binary, replication 10 or more, eigenvalues at most 60 | (1) | 0.000793 |
| binary, an eigenvalue of 60 or more | (2) | 0.00145 |

[theorem_e.py](checks/theorem_e.py) proves each one in exact arithmetic. It counts the real zeros in $`[0,\infty)`$ of numerator and denominator by Sturm's theorem, finds none, and checks the sign at $`s=0`$. For scale, the Sylvester value at $`s=0`$ is about 0.8529. $`\blacksquare`$

The program also refuses seven altered versions of the argument, and compares 40 random designs of this kind, ten for each type of case, with the bounds and with the Sylvester value in exact arithmetic. The referee's own program is [ext_all_designs.py](audit-opus/programs/ext_all_designs.py).
