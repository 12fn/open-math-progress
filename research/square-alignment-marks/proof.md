# Square alignment marks with certified peak–sidelobe distances

## Problem and results

Jerod Michel, [arXiv:1609.04530v1, §6, problem 2, p. 14](https://arxiv.org/pdf/1609.04530#page=14), asks

> Find new ways of constructing square binary matrices with good aperiodic autocorrelation properties.

The criterion is due to [Skirlo, Lu and Soljačić, arXiv:1408.6915](https://arxiv.org/abs/1408.6915), who found the optimal square matrices up to order 7 by exhaustive search and gave two upper bounds in their section V. Michel's problem 1 on the same page asks for a tight general upper bound or an improvement of theirs. Our upper bounds 58, 66, 75, 95 and 116 speak to that problem at five orders only; the two bounds of Skirlo et al., combined and maximised over the number of ones, give 83, 96, 110, 140 and 174 there. The converse in Theorem 3 gives $`n^2/4+O(n^{4/3})`$ for all orders.

Here is a quantitative answer using the five unstarred comparisons in Table 1, followed by a construction for arbitrarily large orders. The five targets are our choice. The question itself sets no numerical threshold.

For $`n\ge 2`$, let $`S=\{0,\ldots,n-1\}^2`$ and let $`R`$ be a binary function on $`S`$, zero elsewhere. With the convention of (1) and p. 2 of the paper, put
```math
p=\sum_{x\in S}R_x,\quad A_h=\sum_{x\in S}R_x R_{x+h},
\quad D_h=p-A_h,\quad Q(R)=\min_{h\in\mathbb Z^2\setminus\{0\}}D_h,
\quad F(n)=\max_R Q(R).
```
Thus $`p=A_0`$. Write $`H=\{1-n,\ldots,n-1\}^2\setminus\{0\}`$. All $`A_h`$ outside $`H\cup\{0\}`$ vanish, so we can restrict the minimum to $`H`$. In particular both signs of each coordinate matter. We address the primary distance criterion only.

**Theorem 1.** At each order in the table there is a transpose-symmetric square binary mark with the displayed weight, sidelobe maximum $`s`$, distance $`Q`$, and multiplicity $`m=|\{h\in H:A_h=s\}|`$. The last column is an inclusive enclosure of the unrestricted optimum.

| $`n`$ | Michel, printed | $`p`$ | $`s`$ | $`Q`$ | $`m`$ | $`F(n)`$ |
|---:|---:|---:|---:|---:|---:|---:|
|13|52|100|43|57|2|57–58|
|14|56|118|52|66|16|66|
|15|62|132|57|75|20|75|
|17|84|172|78|94|8|94–95|
|19|96|211|95|116|28|116|

In particular all five inequalities are strict. The three singleton enclosures also give the optimum within the transpose-symmetric class, since the witnesses have that symmetry.

**Theorem 2.** For $`n=13,17`$, let $`T`$ be 58, 95 respectively. For every choice of nonnegative real weights on $`H`$ summing to 1, some binary mark has weighted mean $`D_h`$ strictly above $`T`$. Thus a single weighted mean valid on all grids cannot exclude the larger endpoint in either remaining enclosure.

**Theorem 3.** Write $`F_{\rm sym}(n)`$ for the same maximum restricted to transpose-symmetric marks. A deterministic polynomial-time construction gives, as $`n\to\infty`$,
```math
F(n)\ \ge\ F_{\rm sym}(n)\ \ge\ \frac{n^2}{4}+\frac{\sqrt[3]{3/2}}4\, n^{4/3} - O(n\sqrt{\log n}).
```
Together with an elementary converse this gives $`F(n)-n^2/4=\Theta(n^{4/3})`$. The same order holds under transpose symmetry. The orders in Theorem 1 use separate, explicit witnesses.

## Construction and verification of the five marks

Read each [grid](certificates/) named by its order from top to bottom, with one character per pixel. These literals specify the construction completely. For discovery, start with higher occupation probability at the edge. Change the diagonal singleton or reflected pair belonging to one entry, or flip two such orbits of opposite values. Use the soft minimum
```math
-\alpha^{-1}\log \sum_h \exp(-\alpha D_h)
```
over a short list of small shifts to guide simulated annealing. The score rewards increasing several of the smallest distances together. For an isolated change of $`R_x`$ by $`e`$, the distance changes by $`e(1-R_{x-h}-R_{x+h})`$. For simultaneous changes one also subtracts $`e_xe_{x+h}`$ for each affected ordered edge. Selection by short shifts has no role in the proof.

Let $`P`$ be the set of ones in a grid. For each ordered pair of distinct points of $`P`$, add one to the bin for the second minus the first. The bin for $`h`$ now counts precisely the summands of $`A_h`$ equal to one. Missing bins in $`H`$ count as zero. Taking the largest count, its multiplicity and $`|P|`$ gives the middle columns of Theorem 1. [verify_grid.py](verify_grid.py) implements this calculation and prints all multiplicities. [Marks.lean](lean/Marks.lean) independently proves the peak, maximum sidelobe, distance and strict comparison for each literal by the kernel. [independent.py](independent.py) checks correspondence to the grid files and uses bit intersections.

### A problem with the published benchmarks

The comparison is to the **printed** numbers. In fact, with (1) the five numbers cannot be attained by the one-pixel-border construction in §5 as described there.

For $`n\ge3`$ suppose the $`(n-2)`$-square interior is circulant in the sense of §2.1, so its entries depend only on $`i-j`$ modulo $`n-2`$. Allow any binary border. Along each ordinary northwest–southeast diagonal, the interior part is constant. The difference $`p-A_{(1,1)}`$ counts runs of ones on those diagonals, since it counts their final pixels. A diagonal of length at least three has only its two endpoints outside the interior, hence at most two runs. The two diagonals of length one and two of length two have at most one run each. Consequently
```math
Q\le p-A_{(1,1)} \le 2(2n-5)+4=4n-6.
```
This lies strictly below all five printed targets at the indicated orders. The direction $`(1,-1)`$ gives the same obstruction with the opposite circulant convention. An assertion in the proof of Theorem 3.3 about the maximum lying on a coordinate axis does not follow from comparing shifts within a row. Translating both coordinates preserves the diagonal pattern.

For a direct check at small order, Example 5.2 on [p. 13](https://arxiv.org/pdf/1609.04530#page=13) displays the [matrix transcribed here](certificates/ex52.grid). The paper gives 18. The literal has $`p=30`$ and $`s=14`$, hence $`Q=16`$. The ordered-pair check, bit check and Lean file include this example. These observations concern the arXiv version and the displayed data. No validity of the paper's construction theorems is assumed.

## Proof of the upper bounds

The certificates encode quadratic inequalities with integer coefficients after clearing denominators. We describe the entire verification rule. No conclusion depends on the precision of the numerical optimizer.

Let $`N=n^2`$, $`y_i=2R_i-1`$ for row-major indices $`1\le i\le N`$, and $`y_{N+1}=u=1`$. Homogenize with $`R_i=(u+y_i)/2`$ and use $`p=\sum_i u(u+y_i)/2`$. For $`a\ge b\ge0,\ 0<a<n`$, let $`O_{ab}`$ contain the distinct signed permutations of $`(a,b)`$. Write $`\overline A_{ab}`$ for their mean overlap. It is computed by summing over all ordered grid-point pairs with such a difference and dividing by $`|O_{ab}|`$, which is 4 on axes and diagonals and 8 elsewhere.

The first letter in each line of an order's .bound file specifies the following data. Decimal fields are exact multiples of $`10^{-14}`$.

* U supplies a constant $`U`$. The two index fields are zero.
* L supplies $`a,b,\lambda_{ab}`$, with $`\lambda_{ab}\ge0`$. Missing weights are zero. Put $`W=\sum\lambda_{ab}>0`$.
* B supplies $`a,b,\beta_{ab}`$. For a pixel $`i`$, the distances to the nearer horizontal and nearer vertical edges, in decreasing order, specify its $`a,b`$. Write $`\beta_i=\beta_{ab}`$. Missing values are zero.
* C supplies $`w\ge0`$ followed by an odd list of signed indices $`v`$ from $`\{\pm1,\ldots,\pm(N+1)\}`$. Repetitions are allowed. Put $`l_v(y)=\sum_{j\in v}\mathrm{sgn}(j)y_{|j|}`$. Average over the eight rotations and reflections $`g`$ of the square, fixing the constant coordinate. Transform each occurrence in the list, counting all eight group elements even for symmetric lists.

Form the homogeneous quadratic
```math
\begin{aligned}
B(y)={}& Uu^2-Wp+\sum_{a,b}\lambda_{ab}\overline A_{ab}
+\sum_{i=1}^N \beta_i(y_i^2-u^2)\\
&-\sum_{(w,v)}\frac{w}{8}\sum_g\big(l_{gv}(y)^2-u^2\big).
\end{aligned}
```
For a mark the diagonal corrections vanish and each $`l_{gv}`$ is an odd integer, so each squared term minus one is nonnegative. If $`B`$ is positive definite, then on every mark
```math
0<B(y)\le U-\sum_{a,b}\lambda_{ab}(p-\overline A_{ab})\le U-WQ.
```
This proof does not impose symmetry or fix the weight of the mark. The integer test uses $`U<(b_*+1)W`$ for the claimed upper endpoint $`b_*`$.

### Matrix verification

[verify_bound.py](verify_bound.py) constructs the symmetric matrix of $`32\cdot10^{14} B`$ in the coordinates $`(y_1,\ldots,y_N,u)`$. For example, each ordered pair in $`O_{ab}`$ adds $`8\cdot10^{14}\lambda_{ab}/|O_{ab}|`$ to each of entries $`(i,j),(i,N+1),(N+1,j),(N+1,N+1)`$. Reversed pairs ensure symmetry. Each transformed list subtracts $`4\cdot10^{14}w`$ times the outer product of its signed multiplicities, with the prescribed constant correction.

The checker only uses integer operations. At a pivot $`p_0>0`$ with remaining column $`v`$ and trailing matrix $`C`$ of size $`k`$, the exact Schur complement would be $`S=C-vv^\top/p_0`$. The checker continues with
```math
C-\lfloor vv^\top/p_0\rfloor-kI=S+E-kI
```
where the floor is entrywise, including for negative arguments. The symmetric matrix $`E`$ has entries in $`[0,1)`$, so $`z^\top E z\le(\sum_i|z_i|)^2\le k z^\top z`$. The computed matrix is therefore a lower bound on $`S`$ in positive semidefinite order. If it is positive definite then so is $`S`$ and hence so is the original matrix by completing the square in the pivot variable. Induction from the final positive pivot proves soundness. Only the lower triangle is updated after checking symmetry.

The exact outputs below give numerators and denominators in the common input unit.

| $`n`$ | $`10^{14}U`$ | $`10^{14}W`$ | $`b_*`$ |
|---:|---:|---:|---:|
|13|5818380861446636|99999999762426|58|
|14|6678188937719965|99999999997152|66|
|15|7579235483637977|99999999982568|75|
|17|9524153972529601|99999999609327|95|
|19|11699556857486215|99999999905101|116|

The [second program](independent.py) works in the coordinates $`(u,R_1,\ldots,R_N)`$, with $`y_i=2R_i-u`$, and builds the matrix $`A`$ of $`8\cdot 10^{14}B`$ by traversing shifts modulo simultaneous negation. It constructs a lower triangular integer matrix $`L`$ row by row. In each off-diagonal position it divides the remaining target entry of $`2^{100}A`$ by the prior diagonal pivot, retaining the floor as the factor entry. The nonnegative remainder is the final residual there. Each diagonal factor is the integer square root rounded down of the remaining diagonal minus $`2^{110}`$, with positivity checked. Thus $`2^{100}A-LL^\top`$ has diagonal at least $`2^{110}`$. The program checks each off-diagonal absolute row sum is less than that. The residual is positive definite by $`2|z_i z_j|\le z_i^2+z_j^2`$. This gives another exact proof of the matrix test. These computations finish Theorem 1.

### Necessary unit-shift values at the open endpoints

Suppose $`Q=T`$ at a nonsingleton upper endpoint. Put
$`e=D_{(1,0)}-T+D_{(0,1)}-T`$, a nonnegative integer. Since opposite shifts agree, the contribution of the unit orbit to the weighted **excess** over $`WT`$ is $`\lambda_{10} e/2`$. The other contributions are nonnegative. Hence $`\lambda_{10}e<2(U-TW)`$. In the common input unit the right side and the coefficient are

| Order | $`2(U-TW)`$ | $`\lambda_{10}`$ | Consequence |
|---:|---:|---:|:---|
|13|36761750451856|36981637555185|$`e=0`$|
|17|48308019287072|32351651545432|$`e\le1`$|

So at 13 both unit distances must equal 58. At 17 at least one must equal 95, and the other can be at most 96. Both checkers test the strict inequalities directly.

## Limits of fixed shift weights

For each of the two orders, the .mix file lists positive integer masses and row-major strings. Choose a string with probability proportional to its mass and apply a uniform square symmetry. For each $`h`$, compute $`\mathbb E D_h`$. [verify_mix.py](verify_mix.py) counts ordered differences of the eight images. The second program instead transforms the shift, counting by row intersections. The minima over $`H`$ are
```math
\frac{46408687015300}{800000000000}>58,\qquad
\frac{76001311028328}{800000000000}>95
```
respectively. For any fixed probability vector $`(w_h)`$, the expectation of $`\sum_h w_h D_h`$ exceeds $`T`$, so at least one mark in the support has that weighted score above $`T`$. This proves Theorem 2. The minimizing shift can depend on the mark. In particular the minimum of the expected distances does not give the distance of an individual grid. This obstruction leaves open bounds using a case split or joint constraints on the distances.

## A construction for all sufficiently large orders

Here is a proof of Theorem 3 independent of the finite computations. It uses no design-existence assumptions. The idea is to spend disjoint pairs of pixels on shifts for which zero padding alone gives little separation.

### Assigning pairs

Let $`m=\lceil n^{2/3}\rceil`$. For sufficiently large $`n`$, take the largest positive integer $`L`$ for which
```math
\tfrac23 n(L^3-L)\le n(n-6m).
```
Thus $`L=(3/2)^{1/3} n^{1/3}+O(1)`$. Indeed the positive real solution of $`x^3-x=\tfrac32(n-6m)`$ lies within one of $`(\tfrac32(n-6m))^{1/3}`$ for large $`n`$, and replacing $`n-6m`$ by $`n`$ there changes the cube root by $`O(m/n^{2/3})`$. Integer sizes can all be computed by integer comparisons.

Plan the pairs **above the main diagonal**. For each nonzero shift $`h=(a,b)`$ of length $`r=|a|+|b|<L`$, take one representative modulo negation, with first nonzero coordinate positive. Request $`k_h=\lfloor n(L-r)/2\rfloor`$ disjoint unordered pairs at difference $`h`$ in that triangle. The number of representatives of length $`r`$ is $`2r`$, by counting the four axial points and four sign choices at each of the $`r-1`$ interior splits of $`r`$, then dividing by two. Hence the number of pixel slots requested above the diagonal satisfies
```math
\sum_h 2k_h\le 2n\sum_{r=1}^{L-1}r(L-r)=\tfrac13 n(L^3-L).
```

Use bands of $`m`$ rows, starting at rows $`0,m,2m,\ldots`$. In a band starting at $`i`$ retain the columns numbered $`i+m,\ldots,n-1`$, using the band only when $`n-i-m\ge m`$. This gives rectangles entirely above the diagonal. At most $`m`$ upper-triangle positions in each row of a used band have been omitted. All unused rows lie within the last $`2m`$ rows and so lose at most $`2m`$ positions each. Thus there are at least $`n(n-1)/2-2nm\ge n(n-6m)/2`$ available slots.

Order the bands from top to bottom, and within each band scan whole columns successively. Allocate consecutive disjoint intervals of the requested lengths in lexicographic order of representatives. Each interval has length $`O(n^{4/3})=O(m^2)`$, so meets only a bounded number of bands since each has at least $`m^2`$ slots. Keep only whole columns within its part of each band, losing $`O(m)`$ slots per interval. This leaves a bounded number of rectangles of height $`m`$ and width $`w\le 2k_h/m=O(n^{2/3})`$.

In a rectangle join a point to its successor at offset $`h`$ whenever both are present. The components are paths, including isolated points, since there is at most one predecessor and successor and scalar product with $`h`$ strictly increases. There are at most $`|a|w+|b|m`$ path starts, counting points missing their predecessors at the two relevant edges. Match consecutive points of each path starting from its first point. At most one point is left per path. This gives at least $`k_h-O(n)`$ pairs, uniformly in $`h`$, since $`m=O(n^{2/3})`$ and $`r=O(n^{1/3})`$. All matches are disjoint, even across different requests. Leave unused positions above or on the diagonal as singletons.

Reflect the matching across the diagonal. The number $`M_h`$ of actual matched pairs at difference $`\pm h`$ in the square is at least
```math
M_h \ge n(L-r)-O(n) \qquad (0<r<L).
```
Indeed the reflected contribution comes from the representative of $`(b,a)`$ up to sign, with the same request size. This also holds when reflection preserves the direction up to sign, because the reflected pairs lie below the diagonal.

### Choosing the bits

Use one independent fair bit for each pair and each singleton in the upper triangle including the diagonal. Put complementary values on each pair, with the first in row-major order taking the bit itself. Copy values by transposition below the diagonal. Every pixel has mean $`1/2`$. Two pixels driven by different bits have product of mean $`1/4`$. For pixels driven by the same bit there are two possibilities. Copies of the same upper-triangle position have product of mean $`1/2`$. Copies of opposite members of a pair have product zero.

For fixed $`h\ne0`$ the first possibility occurs at most $`n`$ times, since the shift from $`(i,j)`$ to its transpose determines $`j-i`$. Each actual matched pair of type $`\pm h`$ accounts for one ordered edge at $`h`$ of the second kind. Further complementary edges can only help. There are $`(n-|a|)(n-|b|)`$ in-bounds ordered edges at $`h\in H`$. Consequently
```math
\mathbb E D_h\ge\frac{n^2}{4}+\frac{nr-|ab|+M_h-n}{4}.
```
If $`r<L`$, the gain in the numerator is at least $`nL-O(n)`$ by the matching estimate and $`|ab|\le r^2/4`$. For $`r\ge L`$, the function $`nr-r^2/4`$ is increasing up to $`2n`$, so the same conclusion follows from $`nr-|ab|\ge nL-L^2/4`$. All constants are uniform.

### Derandomization by disjoint sets of bits

We can deterministically lose at most $`O(n\sqrt{\log n})`$ from these means simultaneously. Write
```math
D_h=\sum_{x\in S} X_{h,x},\qquad X_{h,x}=R_x(1-R_{x+h}).
```
These are 0/1 variables. For each fixed shift, each variable reads at most two basic independent bits, and a bit occurs in at most eight variables, as source or target at each of at most four pixels. Join distinct summands if their sets of bits intersect. Maximum degree is at most $`2(8-1)=14`$. Greedily color in row-major order, using the first available of fifteen colors. In each color class the summands are mutually independent because their bit sets are disjoint. This remains true after any partial assignment of the basic bits.

Index all the resulting classes over all shifts in $`H`$ by $`C`$. Let $`S_C`$ be the class sum and $`\mu_C`$ its initial mean. Take the least positive integer $`d`$ with $`2^{d^2}\ge n`$, set $`\delta=d/n`$ and $`\rho=1+\delta`$, and use the rational potential
```math
\Phi=\sum_C \rho^{\lfloor\mu_C\rfloor-S_C}.
```
In a class with summand means $`q_i`$, independence gives
```math
\begin{aligned}
\mathbb E \rho^{\lfloor\mu_C\rfloor-S_C}
&= \rho^{\lfloor\mu_C\rfloor}\prod_i (1-q_i\delta/\rho)\\
&\le \exp\big((\delta-\delta/\rho)\mu_C\big)
\le \exp(d^2).
\end{aligned}
```
Here $`1+x\le e^x`$, $`\sum_i q_i=\mu_C\le n^2`$ and $`\delta-\delta/\rho\le\delta^2`$. There are fewer than $`60n^2`$ classes. Assign bits in order of their earliest pixel, each time choosing the value with smaller conditional expectation of $`\Phi`$, breaking ties toward zero. Keep the centering constants $`\lfloor\mu_C\rfloor`$ unchanged. Since the current conditional expectation is the average of the two next values, the final potential is at most $`60n^2\exp(d^2)`$.

Every term is positive. Taking natural logarithms of its bound and using $`\log \rho\ge\delta/(1+\delta)`$ gives
```math
\mu_C-S_C\le 1+\frac{\log(60n^2)+d^2}{\log \rho}
=O(n\sqrt{\log n}).
```
Indeed $`d=\Theta(\sqrt{\log n})`$. Summing over at most fifteen classes for each shift and substituting $`L`$ proves the lower bound.

This is a polynomial-time deterministic algorithm in $`n`$. The product formula for conditional expectations just uses the updated probabilities for each summand. These are obtained by averaging over at most two unset bits. A common denominator for all conditional terms divides $`n^{n^2}[4(n+d)]^{n^2}`$, by the product formula and the fixed initial floors. Hence exact comparisons require only polynomial bit lengths. Even recomputing all products for each trial bit value takes $`O(n^6)`$ rational operations in total. Computing $`d`$ requires only integer comparisons. No effectiveness of a random search at small orders is assumed.

### Converse at the scale of the second term

Use the standard constant-weight code averaging argument on translates. Take the $`k=t^2`$ distinct offset labels in $`\{0,\ldots,t-1\}^2`$ with $`t\ge2`$ and translate the whole support by each offset into an $`(n+t-1)`$-square. For any two different labels the number of points of the first translate missing from the second is at least $`Q`$. A cell covered by $`c`$ labels contributes $`c(k-c)\le k^2/4`$ to the sum over ordered label pairs. Thus
```math
k(k-1)Q\le (n+t-1)^2k^2/4 .
```
Taking $`t=\lceil n^{1/3}\rceil`$ gives $`F(n)\le n^2/4+(3/4)n^{4/3}+O(n)`$. This proves the stated order of growth together with the construction. The leading constant of the correction remains undetermined.
