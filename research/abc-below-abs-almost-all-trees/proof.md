# The frequency of ABC below ABS in random trees

## 1. Statement

Use a uniform free tree of order $`n`$, either unlabelled (one vote per isomorphism class, U) or labelled (vertex set $`[n]`$, L). In either case use all trees (A) or impose maximum degree **at most** four (4). A free tree has no root or plane order. Put
```math
f(i,j)=\sqrt{\frac{i+j-2}{ij}}-\sqrt{\frac{i+j-2}{i+j}},\qquad
\Theta=X_f,\qquad X_w(T)=\sum_{uv\in E(T)}w(d_u,d_v).
```
Both radicals are in $`[0,1]`$. These are the ABC and ABS summands respectively. The sign is the one in the conclusion of [Ali et al., MATCH 91, 738](https://match.pmf.kg.ac.rs/electronic_versions/Match91/n3/match91n3_725-740.pdf#page=14) and [Problem 7, MATCH 92, 305](https://match.pmf.kg.ac.rs/electronic_versions/Match92/n2/match92n2_271-314.pdf#page=35).

**Theorem 1.** In each model there are constants $`\mu<0,\ v>0`$ such that
```math
E\Theta=n\mu+O(1),\quad \mathrm{Var}\,\Theta=nv+O(1),\qquad
\sup_x\left|\Pr\left\{\frac{\Theta-n\mu}{\sqrt{nv}}\le x\right\}-\Phi_{\rm N}(x)\right|
=O(n^{-1/2}),
```
where $`\Phi_{\rm N}`$ is the standard normal cdf. For every fixed $`\epsilon>0`$, the probability of $`|\Theta/n-\mu|\ge\epsilon`$ is $`O_\epsilon(e^{-c_\epsilon n})`$ for some $`c_\epsilon>0`$.

| Model | Strict lower bound on $`\mu`$ | Strict upper bound |
|---|---:|---:|
| UA | −0.02067708147 | −0.02067708145 |
| U4 | −0.01907920691 | −0.01907920689 |
| LA | −0.02054577993 | −0.02054577991 |
| L4 | −0.01910354215 | −0.01910354213 |

In particular $`t_n/T_n=\Pr(\Theta<0)\to1`$ in UA. The same conclusion holds in the other three rows. Sections 7–8 sharpen the rate. In A the complement is $`\exp(-In+o(n))`$ with a positive finite rate characterized variationally. For chemical trees we give its asymptotic equivalent. Section 9 locates a growth transition in the exceptional count between caps 29 and 30.

## 2. The concentration input and the literature

[Li and Li, arXiv:1003.4810v1](https://arxiv.org/pdf/1003.4810), pp. 2, 9, explicitly count edges of each **fixed unordered** type $`(i,j)`$ in UA. Corollary 4 asserts convergence in probability after division by $`n`$, to $`2w(i,j)/(x_0 b^2)`$ in their notation. Ignore $`(1,1)`$, absent for $`n>2`$. Their specific interpretation on p. 2 matters for $`i=1`$, since the introductory general pattern convention on leaves could otherwise suggest a different count. They use their Theorem 3 and Chebyshev. The two-sided Chebyshev bound follows immediately from their stated variance. Their [bounded-degree companion paper](https://arxiv.org/abs/1004.1778) also studies edge-type moments. The labelled finite-pattern method goes back in particular to [Chyzak, Drmota, Klausner and Kok](https://mathexp.eu/chyzak/Publications/ChyzakDrmotaKlausnerKok-2008-DPR.pdf).

Li and Li also pass from fixed pairs to a full edge sum. Their Section 3 truncates the Randić sum and obtains a linear law of large numbers (Theorem 5, and Corollary 6 for every negative exponent). The same truncation applies to any bounded edge weight. Independently of their proof, Stufler ([arXiv:1412.6333](https://arxiv.org/abs/1412.6333), Theorems 1.2 and 1.3) proves local convergence of uniform unlabelled unrooted trees with restricted degrees and a coupling with a large Pólya tree. Central limit theorems for additive functionals are known for conditioned Galton–Watson trees ([Ralaivaosaona, Šileikis and Wagner](https://arxiv.org/abs/1810.00467), extending Janson) and, for the automorphism count, for rooted and unrooted Pólya trees ([Olsson and Wagner](https://arxiv.org/abs/2211.12801)). Thus the existence of $`\mu`$ and a law of large numbers are not claimed as new. We give a self-contained proof because we need explicit constants, uniform exponential tails and all four models at once.

There is a difficulty upstream of Corollary 4 in the specified preprint. Lemma 1 asks for an outer analytic $`G`$ with nonnegative Taylor coefficients in the independent variables. The natural free-tree expression (13) subtracts a quadratic. Even at marking 1, with independent planted components of sum $`y`$, the unrestricted outer function is $`x\exp(y+\cdots)-y^2/2+P(x^2)/2`$. The pure quadratic at $`x=0`$ is negative and the derivative in $`y`$ at the critical point vanishes. Positivity of the *composed* counting series and finiteness at the radius do not verify that hypothesis or give a uniform singular expansion after cancellation. Also, in the rooted formula just before (12), the last sum for a degree-$`j`$ root should single out children of degree $`i`$, using $`a_0+a_j`$ and $`a_i`$, as in (11). These comments concern the cited arXiv text. We do not claim that the conclusion fails, and we have not compared the journal version.

**Precisely what is used.** We prove the fixed-pair concentration of Corollary 4 below, including identification of its constants, and use it in §5 to pass to a finite sum and then the full limiting mean. No simultaneous growing-cutoff version is assumed. Sections 3–4 independently supply exponential concentration for any bounded symmetric $`w`$, used in Theorem 1 for the rate and also sufficient on its own for the law of large numbers. Thus there is no reliance on the questionable lemma application. The certificate uses the idea of shifting a bounded score to make omissions one-sided, here in both directions.

## 3. A marked free-tree calculation

In fact allow a cap $`d\ge3`$ or $`d=\infty`$, and any real bounded symmetric $`w`$, with $`W=\sup |w|`$. Use ordinary series for U and exponential series for L. In the latter case coefficients equivalently weight a shape by the reciprocal of its automorphism group order. Mark by $`\exp(sX_w)`$. A planted tree has a dummy parent affecting the root's degree but contributing neither vertex nor edge to the score. Let $`Y_i(x,s)`$ count planted trees of root degree $`i`$, $`1\le i\le d`$, and put $`P(x)=\sum_i Y_i(x,0)`$. Use $`\mathcal H=\{1,2,\ldots\}`$ in U and $`\{1\}`$ in L. Write $`S y=\sum_i y_i`$. For independent $`y\in\ell^1`$ define
```math
E_i(z)=\exp\left(z\sum_j e^{s w(i,j)}y_j+
\sum_{\substack{h\in\mathcal H\\h\ge2}}\frac{z^h}{h}
\sum_j e^{hs w(i,j)}Y_j(x^h,hs)\right),\quad
F_i=x[z^{i-1}]E_i(z).
```
Then $`Y=F(x,Y,s)`$. Indeed, selection of any multiset of children has product series with a geometric factor per shape. Taking its logarithm gives precisely the powers $`h`$, with the edge paid for each copy. Labelled sets give just the exponential of the first term by distributing the labels. The size variable $`z`$ counts children.

The free series is $`G(x,Y,s)`$ where
```math
G=x+\sum_i x[z^i]E_i(z)-\tfrac12\sum_{i,j}e^{sw(i,j)}y_i y_j
+\tfrac12{\bf1}_{\rm U}\sum_i e^{sw(i,i)}Y_i(x^2,2s).
\qquad\text{(1)}
```
Indeed the first two terms count a distinguished vertex. Add trees with a distinguished unoriented edge and subtract those with a distinguished directed edge. Cutting gives two planted halves, with the diagonal correction for unordered equal halves in U. The identity follows equivariantly by subdividing all edges. The resulting vertices represent vertices and edges, the incidences represent directed edges, and every vertex other than the canonical center (an original vertex or edge midpoint) corresponds to the first incidence towards it. This preserves the score and works on orbits too. Importantly
```math
G_{y_j}=\sum_i e^{sw(i,j)}(F_i-y_i).
\qquad\text{(2)}
```

### Unmarked singularity

At $`s=0`$ write $`S F=\phi(x,t)`$ with $`t=S y`$. This is $`x`$ times the sum of coefficients of orders $`0,\ldots,d-1`$ of
```math
E(z)=\exp\left(zt+\sum_{h\in\mathcal H,\ h\ge2} z^h P(x^h)/h\right).
```
For infinite cap evaluate at $`z=1`$. Thus $`P=\phi(x,P)`$. Its radius $`\rho`$ is at least $`1/4`$, since the coefficients are bounded by the plane rooted counts, at most $`4^{n-1}`$ by the traversal encoding. Also $`\rho<1`$, since $`P\ge x(1+P+P^2/2)`$ on the positive convergence interval forces $`x\le1/(1+\sqrt2)`$. This inequality also bounds $`\tau=P(\rho)`$ by monotone convergence. The higher powers are analytic there because $`\rho^2<\rho`$. More explicitly, for $`|x|`$ near or below $`\rho`$, $`s`$ small, put $`q=|x|e^{W|s|}`$ with $`q^2<\rho`$. The absolute sum over $`j`$ at power $`h\ge2`$, including the new edge, is bounded by $`P(q^h)=O(q^h)`$, uniformly on slightly smaller closed sets. Hence one can use a circle $`|z|=r>1`$ with $`rq<1`$. On bounded $`y`$-balls the extracted coordinates are $`O(r^{-i})`$ by Cauchy's formula. This proves analyticity of $`F`$ into $`\ell^1`$ and of $`G`$ by locally uniform convergence (the linear forms in $`y`$ are bounded, analytic in $`s`$ by the exponential series). For finite $`d`$ use the corresponding finite space.

By Pringsheim's theorem and the implicit function theorem,
```math
\tau=\phi(\rho,\tau),\qquad 1=\phi_t(\rho,\tau),\qquad
\phi_x,\phi_{tt}>0\quad\text{there}.
\qquad\text{(3)}
```
Inside the positive interval $`\phi_t(x,P(x))<1`$ by differentiation. At other points of the boundary $`|P(x)|<\tau`$ by strict triangle inequality, since all sizes occur. Consequently $`|\phi_t(x,P(x))|<1`$, by domination and the strictly increasing derivative at positive $`t`$. At $`s=0,\ F_y`$ is the rank-one map $`v S`$, $`v_i=\partial_t F_i`$, $`S v=\phi_t`$. Thus $`I-F_y`$ is invertible everywhere on the closed disk except at $`\rho`$ (inside use domination). The boundary values of $`Y`$ exist continuously in norm by absolute convergence.

### Analytic perturbation and cancellation

Near the critical triple solve, for $`y=V(x,t,s)`$,
```math
y=F+e_1(t-S F),
```
where $`e_1`$ is the first unit vector. The derivative of the right side in $`y`$ at the base point is $`(v-e_1)S`$, of square zero. The analytic implicit function theorem in Banach spaces applies. We have $`S V=t`$, and the remaining scalar equation is
```math
H(x,t,s)=S F(x,V,s)-t=0.
```
At zero marking $`H=\phi-t`$. By (3), $`H=H_t=0`$ determines analytic $`\rho(s),\tau(s)`$ through $`\rho,\tau`$. Solving $`H=0`$ for $`x`$ gives $`1-x/\rho(s)=(t-\tau(s))^2 B(t,s)`$ with $`B`$ analytic, $`B(\tau,0)=\phi_{tt}/(2\rho\phi_x)>0`$. Invert after taking the analytic square root of $`B`$. On the branch matching the positive real solution from below, with $`Z=\sqrt{1-x/\rho(s)}`$,
```math
t=\tau(s)-a(s) Z+O(Z^2),\qquad a(0)=\sqrt{2\rho\phi_x/\phi_{tt}}>0 .
```
The expansion is convergent in $`Z,s`$. By (2) the $`Z`$ term of $`G`$ vanishes for **every** nearby $`s`$. At $`s=0`$ the outer function depends only on $`x,t`$ and $`G_t=\phi-t`$. Its $`Z^3`$ coefficient is
```math
g_3(0)=\rho a(0)\phi_x-a(0)^3\phi_{tt}/6
=2\rho a(0)\phi_x/3>0 .
```

Here are details ensuring uniform coefficient transfer. Work in $`u=x/\rho(s)`$. In a fixed small disk around 1 slit along the outward ray the convergent solution above is analytic. On the rest of $`|u|\le1`$, excluding a smaller open disk about 1, the unmarked graph is compact with invertible linearization. The implicit function theorem extends it to a neighborhood uniformly for small complex $`s`$. To see the patching, one can take small disks centered on the compact set, with the solutions agreeing at $`s=0`$ on overlaps by continuation from inside the unit disk (overlapping disks centered in the closed disk intersect its interior). Local uniqueness there gives agreement for small $`s`$ and analytic identity gives agreement throughout each overlap. Take a finite cover, shrinking radii first if needed. Disks meeting the smaller singular disk can be taken to avoid its outward slit, by using centers a positive distance from 1 and radii smaller than that distance. Their overlaps with the singular disk match by the same argument. At the origin this is the counting solution by uniqueness. Compactness gives a common dented disk $`|u|<1+\eta,\ |\arg(u-1)|>\alpha`$ for some $`0<\alpha<\pi/2`$. The local expansion through $`Z^4`$ has uniform remainder $`O(|1-u|^{5/2})`$.

By singularity transfer ([Flajolet–Sedgewick, *Analytic Combinatorics*, VI.1, VI.3–4](https://algo.inria.fr/flajolet/Publications/book.pdf)), uniformly for small complex $`s`$,
```math
[x^n]G(x,Y,s)=C(s)n^{-5/2}\rho(s)^{-n}(1+O(n^{-1})),
\qquad C(s)=g_3(s)/\Gamma(-3/2).
\qquad\text{(4)}
```
Indeed even powers are polynomials, the cubic term uses the binomial expansion, and the remainder costs $`O(n^{-7/2})`$ in the scaled coordinate. Uniformity also follows directly on the transfer contour from a circle of radius $`1/n`$ about 1 and two outward rays at angles between $`\alpha`$ and $`\pi/2`$, where the integral bound uses $`\int_0^\eta r^{5/2}e^{-cnr}\,dr`$, with the remaining arc exponentially small. $`C(0)>0`$.

## 4. Concentration, normality and positive variance

Dividing (4) by its value at zero gives
```math
\log E e^{sX_w}=n L(s)+J(s)+O(n^{-1}),\quad
L=\log(\rho/\rho(s)),\quad J=\log(C(s)/C(0)).
\qquad\text{(5)}
```
Take local logarithms through zero. The error is analytic and zero at zero, hence $`O(|s|/n)`$ on a smaller disk by Cauchy estimates, and its fixed derivatives at zero are $`O(n^{-1})`$. Thus the slopes are $`\mu_w=L'(0),\,v_w=L''(0)\ge0`$ (nonnegativity refers only to variance). For each fixed $`\epsilon>0`$, Markov's inequality at small fixed $`s>0`$ with $`L(s)-s\mu_w<s\epsilon/2`$ gives an exponentially small upper tail at $`n(\mu_w+\epsilon)`$. Use $`-w`$ for the other tail. This is the concentration theorem used here.

If $`v_w>0`$, substitute $`s=it/\sqrt{nv_w}`$ and center by $`n\mu_w`$. For $`|t|\le\delta\sqrt n`$, the logarithm of the resulting characteristic function equals
```math
-t^2/2+O((|t|+|t|^3)/\sqrt n).
```
For small fixed $`\delta`$, the cubic error is bounded by $`t^2/4`$, the linear one by a constant. Integrating the exponential along the segment between logarithms bounds the difference from $`e^{-t^2/2}`$ by $`O(e^{-t^2/4}(|t|+|t|^3)/\sqrt n)`$. [Esseen's smoothing inequality](https://www.math.uci.edu/~rvershyn/papers/berry-esseen.pdf) bounds the cdf error by a constant times the integral of this bound divided by $`|t|`$ up to the cutoff, plus the reciprocal cutoff (the normal density is bounded). This proves the claimed rate.

**Nondegeneracy test.** Suppose two planted shapes of the same order and same root degree have different scores. Fix arbitrarily small real $`\theta\ne0`$ so their phases differ. At $`s=i\theta`$ the series converge absolutely on $`|x|\le\rho`$. Everywhere on $`|x|=\rho`$,
$`\sum_j|Y_j(x,i\theta)|<\tau`$ by strict cancellation in that degree, as the size phases are identical. In the derivative matrix the entry in row $`i`$, column $`j`$ is
$`x e^{i\theta w(i,j)}[z^{i-2}]E_i(z)`$ (zero for row 1). Its modulus is at most the unmarked entry at $`\rho`$, and row 3 gains at least $`\rho(\tau-\sum_j |Y_j|)>0`$ in **every** column. The unmarked column sums equal 1. Hence the $`\ell^1`$ operator norm is strictly below 1. The implicit function theorem extends the solution across the entire circle, by uniqueness and continuity from inside, so (1) has radius strictly larger than $`\rho`$ there. By (4) at zero and Cauchy's estimate, $`E e^{i\theta X_w}\to0`$. If $`v_w=0`$, variances are bounded by (5) and the modulus is at least $`1-\theta^2\mathrm{Var}(X_w)/2`$ by centering and taking real parts. This contradicts decay for sufficiently small $`\theta`$.

For $`f`$ take a four-vertex planted chain rooted at an end and a planted unary root over a fork with two leaves. Both root degrees are 2, and
$`2 f(2,2)+f(1,2)<f(2,3)+2f(1,3)`$ by the radical check in §6.

For clarity, the test is complete for this class of weights. If no such pair exists, set $`a=w(2,2)`$. A chain of size $`m\ge2`$ has score $`am+c_2`$, $`c_2=w(2,1)-2a`$. Placing a unary root above any planted tree of size $`n`$ and degree $`j`$ and comparing to that chain gives score $`an+c_j`$ for the original tree, with $`c_j=a+c_2-w(2,j)`$, including $`c_1=-a`$. Substituting arbitrary children at degree $`i\ge2`$ shows that $`w(i,j)+c_j=k_i`$ is independent of $`j`$, with $`(i-1)k_i=a+c_i`$. Symmetry shows $`k_i+c_i=A`$ independent of $`i\ge2`$, whence $`c_i=A-(A+a)/i`$, also valid at 1. Thus off $`(1,1)`$
```math
w(i,j)=-A+(A+a)(1/i+1/j).
```
Conversely, these weights give $`an+A`$ on every free tree of size at least three by summing incidences. This characterizes all zero variance slopes.

## 5. The edge law and the mean formula

Use $`R_i(x)=Y_i(x,0)`$, $`D(x)=xP'(x)`$, $`B_w(x)=\sum_i \partial_s Y_i(x,0)`$ inside the radius. For $`h\ge1`$ write $`C_h(x)=\sum_{1\le r\le d-h}R_r(x)`$ (all degrees at infinite cap), and
```math
H_w(x)=\sum_{i=2}^d\sum_{j=1}^d w(i,j)
\sum_{\substack{h\in\mathcal H\\h<i}}R_{i-h}(x)R_j(x^h).
```
The two roles of the endpoints are ordered here. Differentiating the child exponential, including the $`h`$ copies of a score which cancel the cycle divisor $`h`$, gives
```math
\begin{split}
(1-C_1)B_w(x)&=H_w(x)+\sum_{h\in\mathcal H,\ h\ge2} C_h(x)B_w(x^h),\\
(1-C_1)D(x)&=P(x)+\sum_{h\in\mathcal H,\ h\ge2} C_h(x)D(x^h).
\end{split}\qquad\text{(6)}
```
Here $`C_1=\phi_t(x,P(x))`$. Define $`N_w,Q`$ as the respective right sides at $`\rho`$. These are finite by the exponential decay in the auxiliary $`z`$ coordinate, $`|B_w|\le W D`$ at positive subcritical points, and $`D(\rho^h)=O(\rho^h)`$. At criticality differentiate the vector equation for $`V(\rho(s),\tau(s),s)`$ and sum. The critical identity $`S F_y=S`$ cancels the unknown vector derivative. The partial derivative $`S F_s=N_w`$ includes derivatives of the higher powers only in addition to the incident edges, and $`\rho S F_x=Q`$. Thus
```math
\mu_w=-\rho'(0)/\rho=N_w/Q.\qquad\text{(7)}
```
For $`w\equiv1`$, $`X_w=n-1`$, so $`N_1=Q`$.

In particular with $`w`$ the indicator of the unordered pair $`(i,j)`$, write $`p_{ij}=N_w/Q`$. This is the constant of Li–Li Corollary 4 in UA. In their parametrization $`P=1-b\sqrt{\rho-x}+\cdots`$, $`\phi_{tt}=1`$, so $`Q=\rho b^2/2`$. Their numerator counts the higher-power mark derivatives and incident occurrences, exactly $`N_w`$ by differentiating the child choices (both orientations for unequal degrees, once for equal). Equation (5) and Chebyshev prove the corollary with these constants, even for the leaf pairs. The exceptional $`(1,1)`$ has zero limiting mass.

Here is the use of fixed-pair concentration. For fixed $`m`$ the finitely many frequencies with $`i\le j\le m`$ converge jointly in probability to $`p_{ij}`$ by a union bound. Their sum leaves mass converging to $`1-\sum_{i\le j\le m}p_{ij}`$ since there are $`n-1`$ edges. This tends to zero as $`m\to\infty`$ by monotone summation in the defining positive series for $`N_1`$, including the planted score sums at subcritical powers. Hence the omitted signed portion for $`f`$, in absolute value bounded by the omitted mass, vanishes in this iterated limit. This gives $`\Theta/n\to\sum p_{ij} f(i,j)=N_f/Q`$ in probability. It neither assumes independent pairs nor transfers a rooted probability law by uniform choice of a vertex.

## 6. Reproducible rational enclosures

The proof uses the four boxes in **boxes.json** with the independent standard-library checker **verify.py**. The exploratory generator **explore.py** only proposes boxes. Here are the complete inequalities implemented. All divisions for certified bounds use rational arithmetic or directed integer rounding.

1. For U compute $`p_n=[x^n]P`$ successively through $`N=100`$. In the multiset product for the children insert $`(1-zx^n)^{-p_n}`$ after reading the coefficient of $`x^{n-1}`$ summed over allowed arities. Keep $`z`$-degrees through three for cap four, set $`z=1`$ in A. The factor coefficient at multiplicity $`m`$ is $`\binom{p_n+m-1}m`$. Updating sizes in descending order uses the previous product only. For $`0<q<1/4`$ the omitted tail for both $`P(q)`$ and $`D(q)`$ is bounded by
```math
T(q)=\frac{(4q)^{N+1}(N+1-4Nq)}{4(1-4q)^2}
```
by summing $`n4^{n-1}q^n`$. Horner evaluation rounds each step outwards in units $`1/S_0`$, $`S_0=10^{32}`$, using rounded arguments too, including an upper argument in $`T`$. For powers $`h>K=42`$ at $`x\le U`$, the total omitted $`D`$, hence also $`P`$, is bounded by
```math
E=\frac{U^{K+1}}{(1-U)(1-4U^{K+1})^2}.
```
This follows from $`D(q)\le q/(1-4q)^2`$. L uses only $`K=1`$ and no higher powers.

2. Denote the proposed radius and height intervals by $`[L,U]`$ and $`[l,u]`$. In A, (3) gives $`\tau=1`$. Bracket the unique solution of
$`x\exp(1+\sum_{h\in\mathcal H,\ h\ge2}P(x^h)/h)=1`$
by comparing at the two endpoints, using the upper sum at $`L`$ and lower at $`U`$ (the checker uses the even stronger common bounds from $`U,L`$, respectively). The exponential through degree 31 has positive remainder at most twice the next term for arguments in $`[0,2]`$.

   For cap four put $`r=P(x^2),\,b=P(x^3)`$ in U and set both to zero in L. Define
```math
A(x,t,r,b)=x(1+t+(t^2+r)/2+(t^3+3tr+2b)/6)-t .
```
The minimum over $`t\ge0`$ is strictly increasing with $`x`$ (the increment is at least the increment of $`x`$), and zero at $`\rho`$ by convexity and (3). All powers used between the trial endpoints and $`\rho`$ are subcritical by the radius bounds in §3. Use common lower and upper bounds $`r_-,b_-,r_+,b_+`$ from the interval endpoints. The checker verifies $`A_t(U,l,r_+,b_+)<0<A_t(L,u,r_-,b_-)`$, locating every minimizing height in the box, also for the lower comparison polynomial at $`U`$. It checks $`A(L,l,r_+,b_+)<0`$ and
```math
A(U,l,r_-,b_-)+A_t(U,l,r_-,b_-)(u-l)>0.
```
The latter uses the tangent at $`l`$ as a lower bound throughout the box. These tests bracket $`\rho,\tau`$.

3. An upper bound $`Q^+`$ for $`Q`$ in A is $`1+\sum_{2\le h\le K}D^+(U^h)+E`$ in U, or 1 in L. For cap four it is $`u+U((1+u)D^+(U^2)+D^+(U^3))`$ in U and $`u`$ in L. This uses $`C_2=x(1+P), C_3=x`$.

4. For $`k=1,\ldots,K`$ retain degrees through $`M=34`$ in A or 4 in the capped models. Compute lower bounds for $`R_i(\rho^k)`$ beginning with $`R_1=x`$ and using
```math
(i-1)R_i(x)=\sum_{h\in\mathcal H,\ h<i}R_{i-h}(x)P(x^h),
```
from the $`z`$-derivative of $`E`$. At exponent 1 use $`l`$ for $`P(\rho)`$, at larger exponents the lower evaluations at $`L^k`$, dropping exponents above $`K`$. For each radical $`\sqrt{a/b}`$, the integer square root of $`\lfloor S_0^2 a/b\rfloor`$ brackets the scaled radical between that integer and its successor. Use the resulting lower weights for **each** of $`1+f,1-f`$, checking nonnegativity. Apply (6) for $`B`$ downwards in $`k`$ from $`K`$ to 2, and form only its right side at 1. Use the retained rows for $`H`$ and truncate $`C_h`$ after $`M-h`$, even in A. Drop powers $`kh>K`$. Every term is nonnegative, and a lower $`C_1`$ makes the positive divisor $`1-C_1`$ larger. Rounding down therefore yields lower bounds $`N^\text{lo}_\pm`$. The comparisons certified are
```math
\mu_{\rm lo}<N^\text{lo}_+/Q^+-1\le \mu_f\le
1-N^\text{lo}_-/Q^+<\mu_{\rm hi}.
```
No numerical tail guess for large degrees is needed. This finishes Theorem 1. The same integer radical routine checks the strict local inequalities in §§4, 7 and 8.

## 7. The logarithmic rate without a cap

For U use $`h(T)=1`$, for L use $`h(T)=1/|\mathrm{Aut}(T)|`$, always summing over shapes. Define
```math
Z_m(t)=\sum_{|T|=m}h(T)e^{t\Theta(T)},\quad
p_m(t)=m^{-1}\log Z_m(t),\quad
A_m=\sum_{|T|=m,\ \Theta(T)\ge0}h(T).
```
Thus in L both the numerator and denominator of the desired probability are divided by $`m!`$.

**Theorem 2.** In both uncapped models $`p(t)=\lim_m p_m(t)`$ exists for every real $`t`$, and
```math
\lim_n n^{-1}\log A_n=\min_{t\ge0}p(t)>0,\qquad
I=p(0)-\min_{t\ge0}p(t)\in(0,\log(1/\rho)).
```
This is an implicit rate, with no assumption of analytic continuation in the tilt all the way to the minimizer.

**Joining rule.** For an ordered list of $`b`$ trees of sizes at least two, join successive members by an edge between leaves, using two distinct leaves for an interior member. This changes the sum of scores by at most $`5(b-1)`$, since each new edge can affect two old edges and $`|f|\le1`$. A path for padding may also be a singleton at the end, with the same bound. Given the final tree on $`n`$ vertices and the set of added edges, the ordered list is recoverable up to reversal, by contracting components after cutting. Hence the multiplicity is at most $`2\binom{n-1}{b-1}`$. For U choose any fixed rule on representatives. For L first distribute the labels by an ordered partition of prescribed sizes, choose labelled trees and select leaves deterministically. Dividing by $`n!`$ gives the product of normalized counts before the multiplicity loss. This also works for constraints or weights depending on the scores of the pieces.

For fixed $`m\ge2`$ take $`k=\lfloor n/m\rfloor`$ pieces of size $`m`$ and pad the remainder with a path if needed. The path has nonnegative score bounded by 2 since $`f(2,2)=0,\ f(1,2)>0`$, and normalized count at least $`1/2`$. The joining rule and $`\binom{N}{r}\le(eN/r)^r`$ give
```math
\liminf_n p_n(t)\ge p_m(t)-\frac{5|t|+\log(em)}m .
```
Taking $`m`$ along a limsup proves existence (boundedness follows from (4) and $`|\Theta|\le n`$). All $`p_m`$ are convex and 1-Lipschitz, so convergence is uniform on compacts by a finite mesh.

**Positive pieces.** Take a skeleton with $`r`$ trivalent vertices and $`r+2`$ leaves, obtained for arbitrarily large $`r`$ by replacing a leaf with a fork. Subdivide every edge once and attach 49 new leaves at each former leaf, now of degree 50. Each trivalent vertex contributes $`3f(2,3)`$, each terminal group contributes $`49f(1,50)+f(2,50)`$, allocating each half of a subdivided edge to its branching end. Their paired sum is $`>1/1000`$ by §6, and the terminal term alone is positive. Fix one such tree $`B`$ with score $`>20`$, size $`b_0`$ and mass $`h_B>0`$. Repeating it by the joining rule gives for $`t\ge0`$
```math
p(t)\ \ge\ \frac{\log h_B+15t-\log(e b_0)}{b_0}.
```
Thus $`p`$ attains its minimum on $`[0,\infty)`$. Since $`p(t)=p(0)+L(t)`$ near 0 by (4), $`p'(0)=\mu<0`$ and the minimum is strictly smaller than $`p(0)=\log(1/\rho)`$.

For each sufficiently large $`m`$, $`p_m`$ has a minimizing $`t_m`$ in a **common bounded** interval of $`[0,\infty)`$, since for some fixed $`T>0`$, $`p_m(T)>p_m(0)`$ eventually and the functions are convex. The minimum values tend to $`\min_{t\ge0} p(t)`$ by uniform convergence and the same convexity argument. Under the probability on size-$`m`$ shapes proportional to $`h e^{t_m\Theta}`$, let $`a_m=E\Theta`$. Then $`a_m\ge0`$ and $`t_m a_m=0`$ by differentiation. For fixed $`m`$, in $`k`$ independent samples the total score is within $`k`$ of $`ka_m`$ with probability at least $`1/2`$ for large $`k`$, by Chebyshev. Removing the tilt gives these lists total product mass at least
```math
\tfrac12 Z_m(t_m)^k e^{-kt_m},
```
and every such list has score at least $`-k`$.

Now take $`k=\lfloor n/(m+b_0)\rfloor`$, interleave one $`B`$ per sample, and pad by a path. At most $`2k`$ joins are needed, so the output has strictly positive score. The multiplicity estimate yields
```math
\liminf_n n^{-1}\log A_n\ge
\frac{m p_m(t_m)-t_m+\log h_B-2\log(e(m+b_0)/2)}{m+b_0}.
```
Let $`m\to\infty`$. The reverse bound follows from $`A_n\le Z_n(t)`$ for every $`t\ge0`$. This also proves the same exponent for the strict positive side.

Finally $`p(t)>0`$ at every finite $`t\ge0`$. For a fixed integer $`q\ge2`$ arrange $`2k+1`$ degree-three vertices in a chain with each successive pair separated by a positive number of degree-two vertices. For each consecutive pair of gaps independently choose lengths $`j,q+1-j`$, $`1\le j\le q`$. Fill remaining valences by single leaves. The order is $`k(q+5)+4`$, and there are at least $`q^k/2`$ shapes by reversal. Automorphisms have order at most 8 (two pairs of end leaves and reversal). At most $`3(2k+1)`$ edges can have nonzero score, by incidence to branching vertices. Hence $`p(t)\ge(\log q-6t)/(q+5)>0`$ on choosing $`q>e^{6t}`$. Applying this at the minimizer finishes the proof.

## 8. Exact leading asymptotics for chemical exceptions

**Theorem 3.** With cap four and $`A_n`$ as in §7 but restricted to that cap, let
```math
K_{\rm U}=\frac1{10!\,8!\,2^8},\qquad K_{\rm L}=\frac{K_{\rm U}}{(3!)^{10}} .
```
Then
```math
A_n=K n^{17}+O(n^{16}),\qquad
\Pr(\Theta\ge0)\sim \frac{K}{C(0)}\,n^{39/2}\rho^n
```
with the corresponding capped constants from (3)–(4). The same estimates hold with strict $`>0`$. In fact the order-17 contribution has positive score.

We use the degree-two subdivision invariance of Ali et al., Proposition 2.2, which also follows at once from the zero score of a (2,2) edge. Call vertices of degree at least three branching vertices. For at least two such vertices form the tree on them by suppressing intervening degree-two chains and ignoring pendant paths. A vertex of original degree $`i\in\{3,4\}`$ and degree $`r`$ in this tree has $`i-r`$ pendant paths. Put $`a_i=f(1,i)`$, $`b_i=f(2,i)`$. A direct internal link has score $`f(i,j)<b_i+b_j`$ by §6, while a link with any positive number of inserted vertices scores exactly $`b_i+b_j`$. A pendant path scores $`a_i`$ if direct and $`b_i+f(1,2)<a_i-0.04`$ otherwise. Hence with $`p`$ long pendant paths the score is at most
```math
\sum_{\rm vertices} c_{ir} - 0.04p,\qquad c_{ir}=(i-r)a_i+r b_i .
```
Here are strict brackets for $`10^5 c_{ir}`$ from the checker.

| $`i`$ | $`r=1`$ | $`r=2`$ | $`r=3`$ | $`r=4`$ |
|---|---|---|---|---|
| 3 | (15128,15130) | (−2560,−2558) | (−20248,−20246) | |
| 4 | (16489,16491) | (−3593,−3590) | (−23677,−23672) | (−43757,−43754) |

Write $`x,y,z`$ for the counts with $`r=2,3,4`$. There are $`2+y+2z`$ ends by the degree sum. Nonnegative score requires
```math
2558x+3755y+10772z+4000p<32982.
\qquad\text{(8)}
```
In particular there are only boundedly many branching vertices. The number of variable lengths (positive numbers of inserted degree-two vertices) is at most
```math
1+x+2y+3z+p=1+J .
```
Twice the left side in (8) is $`3755J+1361x+10279z+4245p`$. Hence $`J\le17`$. At 17 the remaining budget is $`65964-3755\cdot17=2129`$, forcing $`z=p=0`$, $`x\le1`$, thus $`x=1,y=8`$. To have 18 variables all internal links must be subdivided. The slack in (8) at these counts is $`32982-2558-8\cdot3755=384`$. Using a degree-three end or a degree-four vertex at $`r=2,3`$ loses more than this by the table. Thus all ten ends have original degree four and all other branching vertices degree three. Conversely these choices with every internal link subdivided and all pendants direct have strictly positive score since $`10\cdot16489-8\cdot20248-2560>0`$.

There are only finitely many skeletons and choices of long paths. With $`m\ge1`$ variables there are $`O(n^{m-1})`$ positive compositions of the remaining size. Zero variables give bounded size. Trees with at most one branching vertex are paths or have at most four pendant paths, so also contribute $`O(n^{16})`$ or less. All bounds apply in both weightings since $`h\le1`$.

For the leading family there are 19 branching vertices, 31 attached leaves and 18 gap lengths summing to $`n-50`$, giving $`\binom{n-51}{17}`$ assignments for large $`n`$ on each fixed skeleton. Its automorphism group acts faithfully on the links, since vertices of degree at least two are determined by incident links and the ends then determined too. A nonidentity permutation fixes only $`O(n^{16})`$ assignments, since two lengths coincide. Thus U contributes the assignment count divided by the group order up to that error. In L the weighted count is exactly the assignment count divided by the group order and by $`(3!)^{10}`$, by orbit-stabilizer and the free permutations of terminal leaves. No further choices arise along paths. The sum of reciprocal skeleton group orders equals the number of labelled skeletons divided by $`19!`$, namely
```math
\frac{1}{19!}\frac{19!}{10!\,1!\,8!}\frac{17!}{(2!)^8},
```
by the Prüfer code (each label occurs its degree minus one times). Multiplication gives the stated constants. Divide by (4) at zero to conclude.

## 9. A sharp transition at maximum degree 30

**Theorem 4.** For every fixed cap $`d\ge3`$, labelled or unlabelled, the slope is negative and the concentration and normal approximation of Theorem 1 hold. The mass $`A_n`$ of exceptions (labelled counts normalized by $`n!`$) is bounded by a polynomial in $`n`$ for $`3\le d\le29`$, and grows as $`\exp(\lambda_d n+o(n))`$ with $`0<\lambda_d<\log(1/\rho_d)`$ for every $`d\ge30`$. Here $`\rho_d`$ denotes the corresponding unmarked planted radius. For $`d=2`$ the path instead has positive score for $`n\ge3`$.

Use **threshold.json** and **threshold.py**, whose common low-level rational and integer routines are those of §6. The checker does not search for the transition.

*Small caps.* The finite inequalities of §8 for direct internal links and the strict loss on long pendants hold for all $`3\le i,j\le29`$, with no prescribed pendant loss needed. For $`c=0.20235`$ the checker verifies for all these $`i`$ and $`1\le r\le i`$
```math
c_{ir}+(r-2)c\le
\begin{cases}0&r=1,\\-0.0001&r\ge2.\end{cases}
```
All tests use upper radical differences on the left and lower ones on the right. Summing and using $`\sum(r-2)=-2`$ bounds the score by $`2c-0.0001\,\#\{r\ge2\}`$. A nonnegative score therefore bounds the number of non-ends and hence the number of ends, since degrees are bounded. The same fixed skeleton argument as in §8 gives a polynomial bound. Paths and trees with one branching vertex have bounded score and polynomial count as well. Thus there is a constant upper bound on the score of *every* tree under the cap. The mean slope is at most zero and cannot equal zero, since §4 gives a nondegenerate normal limit at scale $`\sqrt n`$, contradicting that upper bound if centered at zero.

*Large caps.* The checker verifies
```math
29f(1,30)+f(2,30)+3f(2,3)>0.00004.
```
Thus the construction of §7 with 29 attached leaves in each group instead of 49 produces a fixed positive piece of score above 20 even at cap 30. Joins at leaves, path padding and the variable-gap chains all respect the cap. Once negativity of the mean is established the entire proof of Theorem 2 applies with the capped partition functions.

Here is the uniform sign test for all $`d\ge30`$, including infinity. Write $`P_d,\tau_d`$ for the capped quantities. Use these trial numbers.

| Model | $`l_0`$ | $`u_0`$ | $`t_0`$ | $`B`$ |
|---|---:|---:|---:|---:|
| U | .33832 | .33833 | 1.0001 | 1.218 |
| L | .36787 | .36789 | 1.0001 | 1.001 |

By coefficientwise domination and §6, $`\rho_d\ge\rho_\infty>l_0`$, and by $`C_1=1`$, $`\tau_d\ge1`$. At any test $`(x,t)`$ the partial derivative $`\phi_t`$ is the sum of the unmarked rows $`x[z^{i-1}]E`$ through $`i=d-1`$. Retain $`1\le i\le29`$ and compute by the row recurrence in §6 with the first power set to $`t`$. In U at higher powers $`h`$ use $`\sum_{n=1}^{30}p_n x^{hn}`$ with the unrestricted U coefficients. These are valid lower bounds since all planted trees through order 30 fit even cap 30. In L omit higher powers. Rounding down as in §6 gives a sum greater than 1 at **both** $`(l_0,t_0)`$ and $`(u_0,1)`$. By monotonicity and (3) we have $`\rho_d<u_0,\ \tau_d<t_0`$. The trials are valid since $`u_0^2<1/4`$.

Every $`C_h\le\tau_d`$. Bound $`Q`$ above by $`t_0`$ times $`1+\sum_{h\in\mathcal H,\ h\ge2}D_\infty(u_0^h)`$, using the same $`K,N`$, Horner bounds and tail as §6. The result is below $`B`$. For a lower bound on $`H_{1-f}(\rho_d)`$, retain only $`i,j\le10,\ h\le7`$ in that sum. Use the row bounds at $`(l_0,1)`$ and for each secondary row at $`l_0^h`$, $`h>1`$, the same 30-term lower series at **all** its powers. The directed lower sum exceeds $`B`$. Thus
```math
Q<B<H_{1-f}(\rho_d)\le N_{1-f},\qquad
\mu_f=1-N_{1-f}/Q<0.
```
This completes the transition proof. The U test also supplies the two coarse numerical inputs for the separate kernel proof in the formalization notes.

## Appendix. Extending the local comparisons to arbitrary degrees

These observations arose while locating the transition. They are independent of the probabilistic part. For all integers $`i,j\ge3`$,
```math
b_i+b_j-f(i,j)>0.0148,\qquad a_i-b_i-f(1,2)>0.04.
```
Moreover $`c_{i1}`$ increases strictly with $`i`$ and $`c_{ir}`$ decreases strictly with $`i`$ at each fixed $`r\ge2`$ on $`i\ge\max(3,r)`$.

For degrees through 50 the tests in **patterns.py** with **patterns.json** verify the two inequalities and successive differences (increments above 0.000057 for ends and decrements above 0.000133 for the other charges, only over that finite range). The checker uses the same rational radical enclosures from §6. For fixed $`i\ge3`$, $`f(i,j)`$ decreases in $`j`$, as its first squared radical is $`1/i+(1-2/i)/j`$ and the second increases. Also $`b_i=1/\sqrt2-\sqrt{i/(i+2)}`$ decreases to $`b_*=1/\sqrt2-1`$. The checker verifies $`b_i+b_*-f(i,50)>0.0148`$ for $`3\le i\le50`$, $`2b_*-f(50,50)>0.0148`$ and $`-b_{50}-f(1,2)>0.04`$. These and $`a_i>0`$ cover the remaining cases.

For monotonicity write $`u=1/i`$, $`0<u\le1/50`$, and rationalize to obtain
```math
a_i=uA,\quad A=\frac{\sqrt{1-u}}{\sqrt{1+u}(1+\sqrt{1+u})},\quad
c_{ir}=(1-ru)A+r(1/\sqrt2-(1+2u)^{-1/2}).
```
Here $`0.48<A\le1/2`$ and
```math
1.23<M=-A'/A=\frac1{2(1-u)}+\frac1{2(1+u)}+
\frac1{2\sqrt{1+u}(1+\sqrt{1+u})}<1.27 .
```
Use $`\sqrt{1-u}>0.989,\sqrt{1+u}<1.01`$. The derivative of the charge with respect to $`u`$ is
$`r((1+2u)^{-3/2}-A)-(1-ru)AM`$.
For $`r=1`$ this is at most $`1-0.48(1+0.98\cdot1.23)<0`$. For $`r\ge2`$ it is at least $`2(0.94-0.5)-1.27/2>0`$, since $`(1+2u)^{-3/2}>0.94`$. Reversing the variable proves the assertions.
