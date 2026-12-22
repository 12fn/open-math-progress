# Unproved patterns

**Update (22 December 2026):** the first conjecture below is now proved, on [a later page](../strip-growth-log-concavity/README.md). The text is kept as it was written.

**Square adjacent-width ratios.** Let $\lambda_j$ be the free square-strip growth factor per unit length for width $j$ vertices (proof §8). I conjecture
```math
\lambda_{j+1}^2>\lambda_j\lambda_{j+2}\quad(j\ge1).
```
This extends the Chang–Shrock strip trend to every width. It would imply $\lambda_{j+1}/\lambda_j>\alpha_0$ since the geometric means converge to the bulk rate and a strictly decreasing ratio sequence must have the same limit.

The sequence of $\lambda_{j+1}/\lambda_j$ for $j=1,\ldots,9$, rounded **down** with error less than $10^{-12}$, is

| j | ratio floor at 12 decimal places |
|---|---|
|1|3.000000000000|
|2|2.913885795591|
|3|2.886789704576|
|4|2.874829797922|
|5|2.868469393043|
|6|2.864670290133|
|7|2.862213752331|
|8|2.860530901422|
|9|2.859326194195|

Thus the inequalities for $1\le j\le8$ are proved. Run `python3 ratios.py` for exact vector tests and the mutation. The successive decreases persist well beyond the precision of the enclosures. This is evidence for the trend, with no proof that it continues.

I tried to deduce the sign from record projection on overlapping pieces. A union record projects to consistent pairs, but the resulting bound sums products of fibre sizes. Dividing the product of totals by the overlap count would require extra control of correlations of those sizes. I have no such inequality. Vertex packing instead gives superadditivity of the logs and face partition gives subadditivity with shifted indices. Neither argument compares the two neighbouring differences. The individual transfer tests compare vectors only at the same width. No other stable new conjectural pattern emerged from the different cuts and the two strip constructions.
