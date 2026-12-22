# Proof: open sets of signals without a unique answer

Both theorems were read by one AI referee, who found no step to repair. No human has read them. Lean checks the core of Theorem 1, see [lean/faithfulness.md](lean/faithfulness.md). Indices of signal entries start at 0.

## Statement

Consider [Jaganathan, Eldar and Hassibi, arXiv:1508.02820v3, §§II, IV](https://arxiv.org/pdf/1508.02820), with no signal entries known in advance. Conjecture IV.1 is quoted in the [README](README.md#exact-statements). We prove the following.

**Theorem 1.** Take $`N=M=16, L=4, W=8`$, with all eight window entries equal to one. There is a Euclidean ball of radius $`10^{-4}`$ in $`\mathbb C^{16}`$ consisting of non-vanishing signals for which program (4) has both the true rank-one matrix and a positive definite matrix as minimizers.

**Theorem 2.** More generally let $`N=M=4L, W=2L`$, where there is an integer $`k\ge1`$ with

```math
4k\le L,\qquad 3L<13k.
```

For the rectangular window the conclusion of Theorem 1 holds with some nonempty open set in place of the specified ball. Moreover, arbitrarily close to that window there are nonempty open sets of complex non-vanishing windows for which, on a common nonempty open set of non-vanishing signals, the true matrix **is not even optimal**. The signal set may depend on the window neighborhood chosen. This includes $`L=4`$, every positive multiple of four, and every $`L\ge40`$. Indeed for $`k=\lfloor L/4\rfloor`$ it suffices that $`3(L-4k)<k`$, automatic for $`k\ge10`$.

Theorem 1 suffices to refute the almost-everywhere or generic assertion. Theorem 2 addresses possible concerns about a special window or a single size. The integer example came from an earlier AI search for this project. The strict improvement will use one more number computed from it. A [separate page](every-hop.md) adds smaller examples and with them every hop $`L\ge3`$.

## 1. The measurement map and trace

Extend the window by zero outside $`0,\ldots,W-1`$. Set $`R=\lceil(N+W-1)/L\rceil`$, $`0\le r<R`$, $`w_{ri}=w[rL-i]`$, $`W_r=\operatorname{diag}(w_{ri})`$, and

```math
J_r=\{0\le i<N:0\le rL-i<W\}.
```

Write $`\zeta=e^{2\pi\mathrm i/N}`$, $`f_m[i]=\zeta^{mi}`$. We use the unnormalized DFT of (1). Program (4) minimizes trace over Hermitian $`B\succeq0`$ with the same values as $`yy^*`$ at all the following measurements, $`1\le m\le M`$.

```math
\begin{aligned}
\mathcal A_{rm}(B)
 &=\operatorname{tr}(W_r^* f_m f_m^* W_r B)
 =f_m^* W_r B W_r^* f_m\\
 &=\sum_{i,j\in J_r} B_{ij}w_{ri}\overline{w_{rj}}\zeta^{m(j-i)} .
\end{aligned}
```

For $`B=yy^*`$ this is $`\left|\sum_i y_i w_{ri}\zeta^{-mi}\right|^2`$. Taking $`m=N`$ gives the same value as bin zero. No time-domain indices wrap. This is the paper's convention (its Figure 1). The matrix P below does not cancel the measurements of a cyclic window model, so the result is not claimed there.

For a Hermitian perturbation $`H`$, sufficient conditions for invisibility are

```math
\sum_{i,i+d\in J_r} w_{ri}\overline{w_{r,i+d}} H_{i,i+d}=0
\qquad(0\le d<W,\ 0\le r<R).\tag{1}
```

Indeed these are the coefficients at nonnegative lags, and those at negative lags are their conjugates. This implication needs no inversion or dimension count.

In both theorems $`R=6`$. Put $`G_q=\{i:0\le i<4L,\ \lceil i/L\rceil=q\}`$ for $`0\le q\le4`$, with other groups empty. Thus $`G_0=\{0\}`$, $`G_q=[(q-1)L+1,qL]`$ for $`1\le q\le3`$, and $`G_4=[3L+1,4L-1]`$, using integer intervals. Each index in $`G_q`$ occurs precisely for $`r=q,q+1`$, since these are the two integers in $`[i/L,i/L+2)`$. Consequently $`J_r=G_{r-1}\cup G_r`$. For the rectangular window

```math
\sum_{r=0}^{5}\sum_{m=1}^{N}\mathcal A_{rm}(B)=2N\operatorname{tr} B.\tag{2}
```

In fact $`\sum_m\zeta^{m(j-i)}`$ is $`N`$ at $`i=j`$ and zero otherwise by the geometric sum. Thus every feasible matrix is optimal here.

## 2. Exact data for the base case

Take

```math
x=(-4,1,-3,-4,3,-3,4,-4,-1,3,-6,1,2,-2,6,-1)^T .
```

The following table gives the symmetric integer matrix $`P`$, each line starting at the diagonal and continuing to column 15. It is also encoded in [certificate.json](checks/certificate.json).

```
0 117479 -195602 -3811 0 -87925 165844 -154371 105635 -20325 -268265 53126 91297 35865 253087 -31937
160393 122302 56260 3811 -83302 123344 14112 0 97152 -50447 31917 43538 -71436 48488 -35173
-244890 -223436 139342 -211553 304218 -266708 -14112 177485 -433307 50802 156018 -117728 426842 -34349
40965 -16345 -25049 83571 -146876 143364 -125944 -227067 63590 58228 125683 210052 -45768
43532 -13701 -7410 50573 -74040 78015 69616 -1792 -15842 -63540 -61098 -14668
45222 -39699 -89053 73598 -123411 -81657 12102 0 102616 73853 658
34985 141388 -74090 137735 142495 -4759 -12102 -118457 -134190 -12939
-184535 29491 33894 -271320 10829 86416 -16783 263698 11258
104328 -160835 45683 24632 -29913 136612 -54214 -21884
310867 18149 -11365 35355 -275522 -5477 0
-345996 24705 94931 -12676 335526 5477
51271 -13199 6960 -27281 -60004
-16142 -29655 -90526 4602
252644 2689 0
-323270 -2689
70626
```

Set $`H=P/100000`$. The sections are

```math
[0,0],\ [0,4],\ [1,8],\ [5,12],\ [9,15],\ [13,15].
```

The exact finite facts used are as follows.

* The sums in (1) vanish, and $`\operatorname{tr} P=0`$. In particular $`P\ne0`$ since $`P_{11}=160393`$ with zero-based indices.
* All leading principal minors of $`B_0=100000xx^T+P-500I`$ are positive.
* $`\|x\|_2^2=184`$, and for Theorem 2 we use $`\sum_{i=0}^{15}iP_{ii}=-527363`$.

[check.py](checks/check.py) verifies these facts independently with integers and rational numbers. To reproduce the determinant computation, start with $`B_0`$, record the top left entry $`p`$, then replace the current matrix by its trailing block minus the outer product of the remaining first column and row divided by $`p`$. At each stage $`p>0`$. Subtracting multiples of the first row to clear the first column in any leading submatrix shows its determinant is $`p`$ times the corresponding smaller determinant after the step. Thus the successive products printed by the checker are the leading minors. The checker also reports that the 32 nonempty nonnegative-lag equations plus trace have rank 31 on real symmetric upper triangles. This rank is incidental.

There is a second certificate in [Lean](lean/Data.lean). It verifies an integer identity $`C B_0=U\operatorname{diag}(D)U^T`$ with $`C>0`$ and all $`D_j>0`$ by kernel evaluation. Positive semidefiniteness of $`B_0`$ alone would suffice below.

## 3. A full-dimensional ball

By Sylvester's criterion $`B_0\succ0`$ over the reals, hence also over the complex numbers by splitting vectors into real and imaginary parts. Therefore

```math
xx^*+H\succ I/200.
```

For $`y=x+h`$ with $`\|h\|_2<10^{-4}`$, all coordinates of $`y`$ are nonzero since $`|x_i|\ge1`$. The triangle inequality and $`\|uv^*\|_{\rm op}=\|u\|_2\|v\|_2`$ give

```math
\|yy^*-xx^*\|_{\rm op}
\le 2\|x\|_2\|h\|_2+\|h\|_2^2
< (40+10^{-4})10^{-4}<1/200.
```

Thus $`yy^*+H\succ0`$. The same fixed $`H`$ works throughout the ball, including at complex signals. Equations (1) and (2) show that $`yy^*`$ and $`yy^*+H`$ are distinct minimizers, proving Theorem 1.

The ball has positive real 32-dimensional Lebesgue measure, for instance because it contains a box with positive side lengths. It is open relative to the non-vanishing locus as well. The success set is therefore not dense there and cannot contain a residual set, by the Baire theorem for open subsets of Euclidean space. Nor can it contain a nonempty Zariski open subset of that locus, since a polynomial vanishing on a ball vanishes identically (apply univariate uniqueness one variable at a time on a box). These arguments concern generic or almost-everywhere success. They do not estimate a success fraction. An alternative of full rank gives no second signal with the same data.

## 4. Extension to more hops

Use the hypotheses of Theorem 2. Place coordinate $`j`$ of the base signal at $`kj`$, setting other entries to zero, and embed $`H`$ on the same rows and columns with other entries zero. Call these $`x'`$ and $`H'`$. For $`j\in[0,15]`$,

```math
\lceil kj/L\rceil=\lceil j/4\rceil .
```

Indeed $`4ak\le aL`$ and $`(4a+1)k>aL`$ for $`a=0,1,2,3`$, using $`a(L-4k)\le3(L-4k)<k`$. Also $`15k<4L`$. Thus sections restrict to precisely the old sections, and the old lags are multiplied by $`k`$. This proves (1) for $`H'`$ and the rectangular window, including all lags with no embedded pairs.

For every unused coordinate add $`\epsilon>0`$ to its diagonal entry in $`H'`$ and subtract the same amount from an embedded entry on the diagonal in the same group $`G_q`$. Every group has an embedded index. Let $`K`$ denote the resulting perturbation. Each transfer preserves all section sums and (1). The matrix $`x'x'^*+K`$ is block diagonal between used and unused indices. Its used block remains positive definite for sufficiently small $`\epsilon`$ by the strict base margin, and the unused block is $`\epsilon I`$. Small complex signal perturbations thus give an open set of strict feasibility. It contains non-vanishing signals, since each zero coordinate may be changed by an arbitrarily small nonzero amount. Restricting to these gives a nonempty open set, and (2) proves the rectangular claim.

For later use let $`q_i=\lceil i/L\rceil`$, $`s_i=q_i L-i\in[0,L-1]`$, and $`h_i=K_{ii}`$. Each group has diagonal sum zero, inductively from the section sums starting with $`J_0`$. Before the transfers,

```math
\sum_i s_i H'_{ii}=-\sum_i i H'_{ii}=527363k/100000>0 .
```

By choosing $`\epsilon`$ small we retain $`\sum_i s_i h_i>0`$. This also ensures $`K\ne0`$.

## 5. Breaking the tie with nearby windows

We construct a path of real positive windows, then allow complex perturbations. The only issue for continuation of (1) at the rectangular window is a dependent diagonal equation.

Write $`A(w)`$ for the six real rows acting on the diagonal in (1). Column $`i`$ has entries $`|w[s_i]|^2`$ and $`|w[L+s_i]|^2`$ in rows $`q_i,q_i+1`$, respectively, and zeros elsewhere. At the rectangle the first five rows are independent and span all vectors constant within each group. Indeed row 0 is the indicator of $`G_0`$, and successive rows add the next group indicator to the previous group indicator. The alternating sum of all six rows vanishes.

Choose a nonconstant $`b\in\mathbb R^L`$ satisfying

```math
\sum_i (-1)^{q_i} b_{s_i} h_i=0.
```

This is just one homogeneous equation in $`L\ge4`$ variables, with a solution space of dimension at least $`L-1>1`$. For sufficiently small $`t>0`$ use positive square roots to define

```math
|w_t[s]|^2=1+t(s+b_s),\qquad
|w_t[L+s]|^2=1+t(s-b_s)\quad(0\le s<L).
```

Keep the first five rows of $`A(w_t)`$ and replace row 5 by the alternating sum of all rows divided by $`2t`$. This is an invertible row operation for $`t>0`$. The replacement row has entries $`(-1)^{q_i}b_{s_i}`$, independent of $`t`$. The new system extends continuously to zero and has full row rank there, since $`s_i`$ runs over every value on $`G_1`$ and the new row is nonconstant there. Its limiting equations annihilate $`h`$ by construction.

For any positive lag $`d<W`$, discard rows with no pairs. The remaining rows of (1) on the $`d`$-th upper diagonal have full row rank even over $`\mathbb C`$ for any non-vanishing window. Row 0 is absent. The first available column $`i`$ in each remaining row is the left endpoint of $`J_r`$, strictly increasing for $`r=1,\dots,5`$. Its coefficient is nonzero. These columns yield a triangular minor.

For each of these systems, including the modified diagonal system, choose a square column minor invertible at zero. Freeze the other unknowns at their values in $`K`$ and solve for the chosen ones by the inverse minor. Invertibility persists locally by continuity of determinant, and the solutions converge to the original entries by continuity of the inverse. Fill the lower diagonals by conjugation. This gives Hermitian $`K(t)\to K`$ satisfying (1) for $`w_t`$, with real diagonal $`h(t)`$. In particular $`x'x'^*+K(t)\succ0`$ for small $`t>0`$.

Summing the original six diagonal equations gives

```math
0=\sum_i(2+2t s_i)h_i(t),
\qquad \operatorname{tr}K(t)=-t\sum_i s_i h_i(t)<0
```

for sufficiently small positive $`t`$. Thus the competing matrix strictly improves trace. For each such fixed $`t`$, the original diagonal system has full row rank by the invertible row operation. The same inverse-minor argument now applies at $`w_t`$ to the original equations for arbitrary nearby complex windows, since their coefficients are continuous in real and imaginary parts. Retain the original zero pattern outside the window. Strict trace decrease and positive definiteness persist on a product of open neighborhoods of $`w_t`$ and $`x'`$. Shrink the window neighborhood to stay non-vanishing and as close to the rectangle as desired, and intersect the signal neighborhood with the non-vanishing locus as in §4. This proves Theorem 2.

## 6. Scope

Theorem III.1 of the source concerns identification up to phase among signals. Theorem IV.1 adds known entries, explicitly the range $`0\le n\le\lfloor L/2\rfloor`$ in condition (iv) of the preprint. Even knowing the first two entries would fix the diagonal at index 1, which the base perturbation changes. Theorem IV.2 takes hop one. None of these statements is refuted. The counterexample is to uniqueness in the convex program itself. It does not analyze a solver's tie-breaking or its final rank-one approximation.
