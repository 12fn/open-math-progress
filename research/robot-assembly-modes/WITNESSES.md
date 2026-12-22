# Reproducible rational all-real examples

Run `python3 -B real_examples.py` using Python 3.10 or later. This produces and checks certificates entirely in memory. The recorded output is [real-checks.txt](real-checks.txt). The computational evidence supplements the all-n proof in [§5](proof.md).

## Inputs

For n from 3 through 8, take the list DATA[n] in [real_examples.py](real_examples.py). Its ith integer pair divided by a million is the Cartesian pin displacement $`d_i=C_i-C_{i+1}`$. Set $`C_1=(0,0)`$ and subtract successively. The list sums to zero. Each moving position is $`X_i=C_i+z_i`$, where here $`z_i`$ is a **real two-vector**. Every spoke has length one. The side squares are
```math
t_1=|d_1|^2+10^{-32},\qquad
t_i=|d_i|^2+10^{-42}\quad (i>1).
```
These exact rationals specify the squared-distance data. The positive lengths themselves may be irrational. The tiny perturbations make the examples sensitive to rounding. Ordinary floating point can round the inputs back to a flexible mechanism.

## Trusted check

The code up to and including `check` suffices to describe the certificate. The rest generates lists of integer center coordinates using decimal arithmetic and the two types of seeds in §5 of the main proof. No accuracy or branch choice by that generator has to be assumed.

Let G consist of the $`2n`$ real quadratic equations
```math
|z_i|^2-1=0,\qquad |d_i+z_i-z_{i+1}|^2-t_i=0.
```
Each center c is an integer array divided by $`K=10^{260}`$. The checker works in units of $`K^{-2}`$ for the squared lengths, with all integer divisions exact by construction. For every center it checks
```math
\|c\|_\infty<2,\qquad \|G(c)\|_\infty<10^{-245},\qquad
|\det G'(c)|>10^{-80}.
```
For the determinant, put $`e_i=d_i+c_i-c_{i+1}`$ where $`c_i`$ is the ith two-vector of the center. Use the formula
```math
|\det G'(c)|=4^n\left|\prod_i[c_i,e_i]-\prod_i[c_{i+1},e_i]\right|
```
where the bracket is the two-dimensional determinant. This is (12) of [the real-count proof](real-counts.md), valid also at approximate centers since it is a polynomial identity. The code checks that the center values $`|d_1+c_1|^2`$ of the scalar are pairwise separated by more than $`10^{-125}`$, by sorting and checking neighboring gaps.

To translate these inequalities into a root certificate use the max norm and its induced matrix norm. At c every Jacobian entry has magnitude below 10, since $`|d_i|<1`$. For $`m=2n\le16`$, the cofactor formula bounds
```math
\|G'(c)^{-1}\|_\infty
       \le m! 10^{m-1}10^{80}<10^{109}.
```
On the closed cube of radius $`\delta=10^{-130}`$ about c the derivative changes in row sum by at most $`16\delta`$ (each edge row has four entries varying by at most $`4\delta`$). The map
```math
z\longmapsto z-G'(c)^{-1}G(z)
```
has Lipschitz constant below $`16\cdot10^{109}\delta<1/2`$, and moves the center by less than $`10^{-136}<\delta/2`$. It maps the cube to itself. The contraction theorem gives a real solution, and the same derivative bound gives an invertible Jacobian there by the geometric series for the inverse. The scalar changes by less than $`16\delta`$ on each cube, so the certified solutions have distinct values.

| n | certified simple real solutions | general complex degree |
|---|---:|---:|
| 3 | 12 | 12 |
| 4 | 28 | 28 |
| 5 | 60 | 60 |
| 6 | 124 | 124 |
| 7 | 252 | 252 |
| 8 | 508 | 508 |

These lists also exhaust the complex solutions at the given data. In fact whenever $`N_n`$ distinct simple solutions occur, each persists in a disjoint neighborhood over all nearby data. If an additional solution existed, choose a disjoint neighborhood of it too. The total incidence space is the graph of the polynomial measurement map from $`(C,X)`$, hence is affine space. The preimage of the good Zariski open from Theorem 1 is dense even in the ordinary complex topology. Therefore the additional solution can be approximated by a solution for nearby generic data, forcing at least $`N_n+1`$ solutions there. This is impossible. This argument rules out even an additional positive-dimensional component.
