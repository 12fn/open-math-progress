# Two scaling limits for directed chip-firing on the quadrant

## Statement and sources

**Theorem (hand proof below).** Start with any integer $M\ge1$ at the origin. Write $N=N(M)$ for the number of rows ever reached, including row zero, and $T=T(M)$ for the number of individual firings. Then
```math
2^{-1/3}M^{2/3}\le N\le (9/2)^{1/3}M^{2/3},
\qquad
\tfrac18 M^{5/3}\le T\le\tfrac34 M^{5/3}\quad(M\ge2\text{ for the lower bound on }T).
```
Moreover
```math
\lim_{M\to\infty}\frac{N(M)}{M^{2/3}}=H,
\qquad \lim_{M\to\infty}\frac{T(M)}{M^{5/3}}=B.
```
The positive constants are characterized by a unique continuous function in §§4–7. In particular
```math
(2/\pi)^{1/3}\le H\le 3(2\pi)^{-1/3},
\qquad
\frac{3^{2/3}}{10}\le B\le
\frac{5H-(3/5)(15/2)^{2/3}}{8}.
```
These assertions specialize to $M=2^n$ without changing the constants.

**Citation and scope.** Ryota Inagaki, Tanya Khovanova and Austin Luo,
[Chip-Firing on the Lattice of Nonnegative Integer Points, arXiv:2601.09125v2](https://arxiv.org/pdf/2601.09125v2),
§2.2 pp. 3–4, §3 pp. 5–6, §4.1 p. 7 and §6.3 pp. 12–14. Their [Proposition 3.1, p. 6](https://arxiv.org/pdf/2601.09125v2#page=6) reads

> We have the following connection:
> $\mu'_2(n)=2T(n).$

This is their **proved** identity for the unnormalized second moment of the stable distribution by signed distance. Their $T(n)$ is our $T(2^n)$. Their $F_n$ records total arrivals, including the starting pile, and its nonzero rows give our height. [Proposition 6.5, p. 13](https://arxiv.org/pdf/2601.09125v2#page=13) bounds that height by $n+\binom n{n/2}$ for even n and $n+1+2\lfloor\binom n{\lfloor n/2\rfloor}/2\rfloor$ for odd n. The growth and limit questions are our extension. The paper states no growth conjecture to quote.

**Credit and method.** Sections 1–2 adapt the row process and the central decrease and binomial estimates of our earlier published result on the bottom triangle of the same process, related to the paper's Theorem 6.1 and Proposition 6.4. Everything needed from it is proved again here. The order $M^{2/3}$ of the height is not new. The public repository FlareZ123/sniper (Agent 26, 4 December 2026) has it, with threshold estimates that also give the two bounds on H, and Left to Solve mo-375252 (Cameron-Lyons, 17 December 2026) has the same order. The order $M^{5/3}$ of the firing count follows from it quickly. The audit of prior work also reports that Zixuan He (19 December 2026) has the recurrence for any mass, the central shape and termination, as in §1. We have not read that paper. The upper height bound in §2 is close to the paper's own proof of Proposition 6.5. The [README](README.md) gives the references. What we did not find elsewhere is the profile, the two limits, the interval for B and the uniform coefficients. Section 3 strengthens a moment packing argument. The rest uses exact discrete solutions and a viscosity comparison argument. The proof is on paper, with citations marked. It relies on no simulation or Lean claim.

## 1. The row dynamics and extinction (hand proof)

Use coordinates $r=x+y,\ d=y-x$. At row r we work on **all** integers $d\equiv r\pmod 2$, with zeros outside the quadrant. Write $u_r(d)$ for the firing count there and $m=\lfloor M/2\rfloor$. One firing consumes two chips and sends one to each child at $(r+1,d\pm1)$. Processing in row order gives
```math
u_0(d)=m\mathbf1_{d=0},\qquad
u_{r+1}(d)=\left\lfloor\frac{u_r(d-1)+u_r(d+1)}2\right\rfloor.       \tag{1}
```
Indeed the numerator is the total received. At most one chip remains. By induction on r, no sequence of legal firings can exceed these counts at any site, since its parents can send at most the counts in (1). Once finite support in space-time is shown, this proves termination for every order. Any play continued to stability must attain all the counts by induction from the root. This extends the paper's Lemmas 2.2–2.3.

Each row is symmetric. Moving outwards along its nonnegative half, the entries strictly decrease until zero and then stay zero. Here are the induction details. Row zero has the property. For a new site $d\ge1$, the old entries at $d-1,d+1,d+3$ are $a,b,c$ in decreasing order allowing zero ties. If $b>0$ then $a-c\ge2$, so the two new floors at d and $d+2$ differ by at least one. If $b=0$ the outer floor is zero. At a new site $d=0$, symmetry gives the old value at 1 as the new center. Its average with the old value at 3 rounds strictly below it if positive, and is zero otherwise.

Put $c_j=u_{2j}(0)$. Then $c_{j+1}=u_{2j+1}(1)=\lfloor(c_j+u_{2j}(2))/2\rfloor$, so each positive $c_j$ drops by at least one and zero persists. Each row has finite support since $|d|\le r$ there. This proves the required finiteness.

For $M\ge2$, let h be the first index with $c_h=0$. The last firing row is $2h-2$, since $u_{2h-1}(1)=0$ and this is a maximum. Its children receive chips, so the last visited row is $2h-1$. Consequently
```math
N=2h,\qquad N\le 2j+2c_j\quad(j\ge0).                         \tag{2}
```
For $M=1$, $(N,T)=(1,0)$. For zero mass both statistics are zero under the empty convention.

## 2. Height bounds (hand proof)

Let $p_r(d)=2^{-r}\binom r{(r+d)/2}$ on the parity grid, zero for out-of-range indices. This is simple symmetric walk from zero. The floor in (1) loses either zero or one half. Induction using the same averaging rule without rounding gives
```math
m p_r(d)-r/2\ \le\ u_r(d)\ \le\ m p_r(d).                         \tag{3}
```
Write $b_j=p_{2j}(0)$. Then
```math
b_j\le(3j+1)^{-1/2}\quad(j\ge0),\qquad b_j\ge(4j)^{-1/2}\quad(j\ge1).
```
Indeed $b_0=1,b_1=1/2$ and $b_{j+1}/b_j=(2j+1)/(2j+2)$. For the upper induction,
$4(j+1)^2(3j+1)-(2j+1)^2(3j+4)=j$.
For the lower induction, $(2j+1)^2\ge4j(j+1)$.

Take $M\ge2$. At $(N-1,1)$, (3) gives $(M-1)b_h\le N-1$ because $p_{2h-1}(1)=b_h$. Thus
$M\le1+(N-1)\sqrt{2N}\le N\sqrt{2N}$.
For the reverse bound put $h=3k+s$, $`s\in\{0,1,2\}`$. From (2)–(3),
```math
M^2\ge4(h-k)^2(3k+1)\ge16h^3/9=2N^3/9.
```
The second inequality follows on expanding
$9(h-k)^2(3k+1)-4h^3=36k^2+9s(4-s)k+s^2(9-4s)\ge0$.
The case $M=1$ also satisfies both bounds.

## 3. Packing in space and time (hand proof)

Sum over the M settled chips. Every firing increases both the sum of row indices and the sum of squared signed distances by two, since
$(d-1)^2+(d+1)^2-2d^2=2$. Both sums start at zero. Thus
```math
\sum r=\sum d^2=2T.                                               \tag{4}
```
This includes the quoted identity for all masses.

Choose $j=r$ for every chip, or $j=N-1-r$ for every chip. Spread each unit uniformly over
$[j,j+1)\times[d-1,d+1)$ in coordinates $(t,z)$. These rectangles are disjoint. Distinct settled chips in one row have distances spaced by at least two. The resulting density is at most $1/2$ on $t\ge0$.

For $a>0$ use cost $at+z^2$. The mass at density $1/2$ in the sublevel of cost $q\ge0$ is
$`\int_0^{q/a}\sqrt{q-at}\,dt=2q^{3/2}/(3a)`$.
Hence the minimum mean cost for mass M is obtained by filling up to
$Q=(3aM/2)^{2/3}$. Indeed, multiplying the actual density minus this filled density by cost minus Q gives a pointwise nonnegative product, and the masses agree. The filled mean is $3Q/5$ by integrating q against the derivative of the sublevel mass. On one rectangle the mean cost is $a(j+1/2)+d^2+1/3$.

For $(j,a)=(r,2)$ and $(N-1-r,5)$, respectively, (4) now gives
```math
\frac{6T}{M}+\frac43\ge\frac35(3M)^{2/3},\qquad
5N-\frac{13}6-\frac{8T}{M}\ge\frac35(15M/2)^{2/3}.              \tag{5}
```
Thus $T/M^{5/3}\ge 3^{2/3}/10-2/(9M^{2/3})$, which for $M\ge6$ exceeds $1/5-2/27>1/8$. For $M=2,3,4,5$ the respective counts are $1,1,5,5$ by (1), which suffice by cubing. For the upper bound use $`(9/2)^{1/3}<413/250`$ and $(15/2)^{2/3}>19/5$ by cubing. Then $`8T/M^{5/3}<5(413/250)-(3/5)(19/5)<6`$. This completes the elementary part.

## 4. Scaling and the limiting problem (hand proof)

Set $L=M^{1/3}$, which need not be integral. Use the grid values
```math
U_M(t,z)=L^{-2}u_r(d),\qquad (t,z)=(r/L^2,d/L),\quad d\equiv r\pmod 2.
```
Write $G(t,z)=(2\pi t)^{-1/2}\exp(-z^2/(2t))$ for $t>0$. We will show local uniform convergence on positive times to the unique continuous function U with
```math
\max(0,G-t/2)\le U\le G,\qquad U=0\text{ for }t\ge2,          \tag{6}
```
and the following test conditions at every point of $(0,\infty)\times\mathbb R$, for all integers k and all twice continuously differentiable test functions $\phi(t,z)$.
```math
\begin{array}{lll}
\phi\text{ touches from above},&\phi_{zz}<k+1 &\Longrightarrow\quad \phi_t\le k/2,\\
\phi\text{ touches from below},&\phi_{zz}>k   &\Longrightarrow\quad \phi_t\ge k/2 .
\end{array}                                                       \tag{7}
```
Touching from above means equality at the point and local domination, and conversely for below. At smooth points with nonintegral curvature this says $2U_t=\lfloor U_{zz}\rfloor$. At integer curvature j it allows $j-1\le 2U_t\le j$. We use only (7), without assuming differentiability or a continuous rounding function.

Let V and W be the upper and lower limits, respectively, over all sequences of grid points tending to the given point as $M\to\infty$. More precisely, use the limit as $\epsilon\downarrow0$ of the supremum or infimum over $M>1/\epsilon$ and grid points within $\epsilon$. They are respectively upper and lower semicontinuous by neighborhood inclusion. Every point is approached by grid points. On compact subsets at positive times,
```math
L^{-2}m p_r(d)=G(t,z)+o(1)
```
uniformly on the grid. Indeed, by **Stirling's formula** (standard citation), for $|d|=O(\sqrt r)$, setting $w=d/r$, the prefactor in the binomial probability is
$\sqrt{2/(\pi r(1-w^2))}(1+O(1/r))$, and its exponential has logarithm
```math
-\tfrac r2[(1+w)\log(1+w)+(1-w)\log(1-w)]
=-d^2/(2r)+O(rw^4).
```
Here $rw^4=O(1/r)$ and $m/L^3\to1/2$. The factor two from the parity grid is essential. Thus (3) and the uniform height bound give (6) for both V and W. In particular both are locally bounded.

## 5. Exact tests for rounding (hand proof)

For any integer k define, on the entire parity grid,
```math
P_k(r,d)=k(d^2+r)/2,\qquad
Q_k(r,d)=P_k(r,d)+(d^2-d)/2 .
```
Both are integers, even for negative k. Each is an exact solution of the update rule in (1), with its own initial row in place of the point source. The average of the two parents of $P_k$ equals the child. For $Q_k$ it exceeds the child by precisely $1/2$, which the floor removes. Adding any $A d+C$ with integer A and C preserves these facts. These comparisons can use negative values because the floor rule is monotone on all integers.

After division by $L^2$ the two solutions have time slope $k/2$ and spatial curvatures k and $k+1$ respectively. They approximate **any** polynomial
```math
D(t,z)=b+p(z-z_0)+\tfrac a2(z-z_0)^2+\tfrac k2(t-t_0),\qquad
a\in\{k,k+1\},                                                  \tag{8}
```
uniformly on compact sets. Use $P_k$ for k and $Q_k$ for $k+1$, and round $L(p-a z_0)$ and $L^2(b-p z_0+a z_0^2/2-k t_0/2)$ to obtain A and C. The extra linear term of $Q_k/L^2$ is $-z/(2L)$ and tends uniformly to zero there.

We prove the upper test of (7) for V. Suppose at $(t_0,z_0)$ we had $`\phi_{zz}<k+1`$ and $\phi_t>k/2$. Use (8) with $b=\phi(t_0,z_0),\ p=\phi_z(t_0,z_0),\ a=k+1$. On a sufficiently small closed backward rectangle
$[t_0-h,t_0]\times[z_0-\rho,z_0+\rho]$ with $t_0-h>0$, we have
```math
D-\phi\ge c((z-z_0)^2+t_0-t),\qquad c>0.
```
Indeed the spatial inequality holds on the top by the second derivative gap. Integrate the time derivative gap backwards at each fixed z. Take the rectangle inside the touching neighborhood. Thus $D-V$ has a positive uniform margin on its bottom and both sides.

Here are the details of passing the boundary comparison to the discrete process. Take grid points $(t_M,z_M)\to(t_0,z_0)$ along a subsequence attaining V. Use rows from the first grid time at least $t_0-h$ through $t_M$, and interior sites $`|z-z_0|<\rho`$. Compare on the first row inside the interval, and on the exterior strips $\rho\le|z-z_0|\le\rho+1/L$ through the last row. Subtract a fixed positive number smaller than half the margin from b in (8) before making the exact approximations. Eventually these scaled solutions dominate $U_M$ on that discrete boundary. Otherwise a subsequence of violating points converges to a point on the bottom or sides, contradicting the definition of V and the uniform approximation. This works even if $t_M>t_0$, since its excess tends to zero. Every parent needed inside belongs to the previous interior or the strips. Induction by (1) gives domination at $(t_M,z_M)$, contradicting equality in the limit at the contact.

For the lower test of W, a violation has $\phi_{zz}>k$ and $`\phi_t<k/2`$. Use $a=k$ and the same tangent data. Now $\phi-D$ has the stated positive lower bound, so $W-D$ has a uniform boundary margin. Raise b by less than half the margin and use the lower limit on a sequence attaining W. The solutions stay below the discrete values by the same induction, again impossible.

## 6. Uniqueness with a discontinuous rounding rule (hand proof with one cited lemma)

We show $V\le W$ for **any** upper semicontinuous V and lower semicontinuous W satisfying (6) and their respective halves of (7). The key is to force a strict gap between the two tested curvatures.

Suppose $V-W=\eta>0$ at an interior point $`(t_*,z_*)`$. Take a compact rectangle
$K=[\tau,3]\times[-R,R]$ containing this point in its interior, with $V-W\le\eta/4$ on its boundary. This is possible since the gap is at most $t/2$ near zero, both functions vanish after time 2, and G tends uniformly to zero at spatial infinity on $[\tau,3]$. Choose $\delta,\epsilon>0$ with $`3\delta+\epsilon R^2<\eta/4`$. Then
```math
f(t,z)=V(t,z)+\epsilon z^2-\delta t
```
satisfies $f-W>3\eta/4$ at the chosen point and $`f-W<\eta/2`$ on the boundary. Maximize
```math
f(X)-W(Y)-\tfrac\alpha2 |X-Y|^2\quad\text{over }K^2,
\qquad X=(t,z),\quad Y=(s,y).
```
For sufficiently large $\alpha$ all maximizers are interior. In fact the functions are bounded there, so $|X-Y|\to0$. Any cluster point on the common diagonal has gap $f-W$ at least $3\eta/4$ by semicontinuity and comparison with the chosen diagonal point.

**Citation.** Apply Crandall, Ishii and Lions, [User's guide to viscosity solutions of second order partial differential equations](https://www.math.stonybrook.edu/~blaine/UsersGuide.pdf#page=16), Bull. AMS 27 (1992), Theorem 3.2, pp. 16–17, (3.8), to $f,-W$ and this smooth penalty. Use the ordinary theorem in two variables including time. It gives a closed upper second-order jet $(p,A)$ of f at X and a closed lower jet $(p,B_0)$ of W at Y with the same $p=\alpha(X-Y)$ and $A\le B_0$. Indeed the Hessian of the penalty and its square annihilate $(v,v)$, so its block matrix bound applied to that vector gives $v^T(A-B_0)v\le0$.

For clarity, an upper jet gives a local upper Taylor bound with linear coefficient p, quadratic term $h^TAh/2$ and remainder $o(|h|^2)$. A closed jet is a limit of such jets at nearby points with converging function values. Lower jets reverse the inequality. Thus (7) applies to the corresponding closed jets whenever the curvature hypothesis is strict. For an ordinary jet add an arbitrarily small positive multiple of $|h|^2$ for an upper test or subtract it for a lower test. For a closed jet pass to the limit, since the strict curvature condition holds eventually.

Subtracting the smooth perturbation from f gives for V a closed upper jet of time derivative $p_t+\delta$ and spatial curvature $a=A_{zz}-2\epsilon$. The lower jet for W has time derivative $p_t$ and spatial curvature $b=(B_0)_{yy}$. Crucially $`a<b`$. Take $k=\lfloor a\rfloor$, so $`a<k+1`$ and $b>k$. Conditions (7) give
```math
p_t+\delta\le k/2\le p_t,
```
a contradiction. No continuity of a floor function at an integer was used.

For our grid limits $W\le V$ by definition. Equality gives a continuous function U, unique by the same comparison in both directions. Convergence to U is uniform over the grid on every compact subset at positive times. A sequence violating that assertion would have a convergent subsequence of points and contradict one of the two limits.

## 7. Extracting the constants (hand proof)

**Height.** Define
```math
H=\sup\{t>0: U(t,0)>0\}.
```
By (6), $H\le2$ and $H\ge (2/\pi)^{1/3}$, since $G(t,0)>t/2$ below the latter time. For fixed $t>0$, choose $j=\lfloor tL^2/2\rfloor$. We have $c_j/L^2\to U(t,0)$. If this limit is positive, row $2j$ fires eventually, so $\liminf N/L^2\ge t$. Taking the supremum gives the lower bound H. Conversely (2) yields
```math
\limsup N/L^2\le t+2U(t,0)\qquad(t>0).                           \tag{9}
```
Use any $t>H$, then let it decrease to H. This proves convergence, including control of rows with only microscopic activity. In particular (9) forces positivity at the center for every $`0<t<H`$. The upper bound for H follows from (9) and $U\le G$ at $t=(2\pi)^{-1/3}$.

**Total work.** Define
```math
B=\tfrac12\int_0^2\int_{\mathbb R} U(t,z)\,dz\,dt.
```
This is finite by (6). The discrete expression is
```math
\frac{T}{L^5}=\tfrac12\sum_{r,d}\frac1{L^2}\frac2L\,
U_M(r/L^2,d/L),
```
where d steps by two and the sum vanishes beyond $r=2L^2$ by §2. On any rectangle $[\tau,2]\times[-R,R]$ with $\tau>0$, this converges to the corresponding integral with factor $1/2$ by local uniform convergence and ordinary Riemann summation. The alternating horizontal offset is at most one mesh width.

By (3), $\sum_d u_r(d)\le m$, so the normalized contribution for $`r<\tau L^2`$ is at most $(\tau+L^{-2})/2$. Further, $\sum_d d^2p_r(d)=r$ by the one-step variance increment. Thus the normalized tail for $|d|>RL$ is bounded by
```math
L^{-5}\sum_{0\le r\le 2L^2} m\frac r{R^2L^2}
\le (2+L^{-2})/R^2 .
```
The continuous integral has vanishing corresponding tails by $U\le G$ and Gaussian integrability. Sending $\tau\downarrow0$ and $R\to\infty$ proves the asserted limit. Dividing (5) by $M^{2/3}$ and passing to the limit gives the stated bounds for B. This finishes the proof.

## Conventions and verification

**Hand proof.** The largest row index visited is $N-1$. For $M\ge2$ the number of rows with a firing is also $N-1$, and the largest firing index is $N-2$. The last visited row retains its chips. Thus greatest occupied height after stabilization has the same leading constant. Counting *how many* rows still contain chips can give a different statistic, since the intermediate table includes rows that empty out. At $M=4$, only rows 2 and 3 retain chips, but $N=4$. An odd extra chip at the root changes neither T nor N relative to the preceding even mass for $M\ge3$.

**Exact computation, separate from the proof.** See [check.py](check.py) and [check.out](check.out) for finite tests. They are unnecessary for any limiting step. No effective convergence rate or closed-form evaluation of H or B is asserted.
