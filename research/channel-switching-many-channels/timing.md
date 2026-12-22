# Three channels require more than either timer

*Written by an AI agent and read by two AI referees from one other vendor. No human has reviewed it. The loss proved here is strict but, for the best cool-off, very small. Numbers are in [README.md](README.md#how-much-do-the-timers-lose).*

We use the value and bias in [the order proof](proof.md). Throughout
this file $`n=3,\ 0<c<a^2`$ and the objective is the average. The
following strict comparison is analytic.

**Theorem 3.** Even the best constant cool-off and the best constant
call gap both have strictly smaller value than the optimum. This includes
any fixed threshold on the largest hidden belief with the cyclic order.
Section 5 below gives exact bounds for the competing class, including
an example. No assertion of strictness between the two timer families
is needed.

## 1. Necessary equalities

Measure ages in units of $`a`$ units of real time, and keep rewards and
biases unchanged. Write
```math
p(u)=a(1-e^{-u}),\qquad h_i(u,v)=H_i(p(u),p(v)),\quad u\ge v\ge0.
```
These ages are the times since the two bad departures. Write
$`F_i(u)=h_i(u,0),\ D(u)=F_1(u)-F_0(u)`$, and let
```math
S(u,v)= F_0(v)+p(u)D(v)-c.
```
Here $`S`$ is the value after switching, including the fee. We have
$`h_0\ge S`$. Write $`\partial=\partial_u+\partial_v`$ for flow
differentiation, and $`\Delta=h_1-h_0`$. Then
```math
\partial h_1=a(g-1)+b\Delta,\qquad
\partial h_0\le a(g-\Delta).                                  \tag{10}
```
Equalities along flow segments are understood in integrated form, so
the equality for good has a continuous right side and holds classically
along the flow. The hidden beliefs at entry to a visit have ages
$`(y,0)`$ for previous visit length $`y`$. In these units the two
timers with parameter $`s>0`$ impose a minimum duration
```math
m(y)=(s-y)^+\quad\text{or}\quad m(y)=s
```
respectively. After the minimum, leave at once when bad. Both visit the
channels in the fixed cycle and leave only a bad one. The first is the
cool-off, a minimum time $`s`$ since the destination was last left. The
second is the call gap, a minimum time $`s`$ since the last change.

Suppose one such timer were average optimal. We claim for every
$`y\ge0`$ in the cool-off case, or $`y\ge s`$ in the call-gap case,
that
```math
\begin{array}{ll}
\partial h_0=a(g-\Delta) &\text{along }(y+t,t),\quad 0<t<m(y),\\
h_0=S &\text{at }(y+t,t),\quad t\ge m(y).
\end{array}                                                 \tag{11}
```
Here is a support argument justifying pointwise use of these equalities.
One may start with two previous durations at least $`s`$, i.e. give
initial product priors of these ages, or discard the initial cycle.
At all subsequent entries the success probability is at least
$`Q=p(s)>0`$ and the failure probability at least $`b`$. The expected
visit length given entry information before reveal is at most
$`s+1/b`$. Thus the expected number of starts by time $`t`$ grows
at least linearly, by covering the time interval by full visits and
conditioning before each start.

From any start the next length has a density bounded below on any
fixed compact interval inside $`(s,\infty)`$, by entering good and
staying good to the first failure. After such a length the next
minimum is zero for cool-off and $`s`$ for a call gap. The following
length can consequently be placed with uniformly positive probability
in any chosen open bounded interval inside the indicated support for
$`y`$, again by an initial good spell. On the third visit, a positive
integrated waiting deficit on a compact subinterval before $`m(y)`$
would persist for nearby $`y`$ by continuity of the endpoints and
integral in (10). It is incurred with uniformly positive probability
by entering and remaining bad. A positive intervention deficit at
a time strictly past $`m(y)`$ also persists on an open set and is
incurred with uniformly positive probability by a first failure there.
In either case the three visits needed to incur this deficit on these
events take at most a fixed time. Sum conditional expectations over
starts sufficiently before the horizon. Each third visit is distinct,
so this would give a linear expected deficit in (8), impossible.
Continuity extends the integrated statements and contact to the
endpoints, proving (11). The same uniform argument with a prescribed
initial cycle works from any initialization.

At a switch boundary with positive minimum, the derivative along
the incoming flow of $`h_0`$ is $`a(g-\Delta)`$. Since $`h_0-S\ge0`$
and vanishes there, the left derivative of $`S`$ is at least this
number. By (10) and contact on the outgoing flow its right derivative
is at most this number. For fixed $`u`$, $`S`$ is convex in $`p(v)`$,
being a positive mixture of convex sections of $`H`$ minus the fee.
The other term in the flow derivative, $`a e^{-u}D(v)`$, is continuous.
Thus the left derivative cannot exceed the right derivative, and
both are equal. In particular at these boundaries
```math
R(u,v):=\partial S(u,v)+a(h_1(u,v)-S(u,v)-g)=0.              \tag{12}
```
Because both mixture weights are positive, the two sections $`F_i`$
are differentiable at every such positive $`v`$. Convexity in belief
makes their derivatives continuous there, with finite one-sided
limits at finite endpoints by Lipschitz continuity.

Whenever the whole forward ray is in the second part of (11), integration
of the good equation with bounded terminal value gives
```math
h_1(u,v)=a(1-g)/b+\int_0^\infty b e^{-bt}S(u+t,v+t)\,dt,
\qquad J(v)=\int_0^\infty b e^{-(1+b)t}D(v+t)\,dt.            \tag{13}
```
Thus as a function of the older belief on such a region $`h_1`$ has
slope $`J(v)`$. The formulas also hold at the boundary by continuity.

## 2. Call-gapping

At $`v=s,u\ge 2s`$ equation (12) holds. On $`y\ge s`$, (11)
requires waiting a whole duration $`s`$ from $`(y,0)`$ in either state.
The difference of the two flow equations gives
$`\partial(\Delta-a)=\Delta-a`$ during that wait. With $`r=e^{-s}`$,
```math
D(y)=a+r(\Delta(y+s,s)-a).
```
At the endpoint use (13). Consequently $`D`$ is affine in $`p(y)`$
for $`y\ge s`$, with slope $`L=r^2(J(s)-D(s))`$. Substitution into
the integral gives
```math
J(s)=\frac b{1+b}D(s)+\frac{b a r}{(1+b)(2+b)} L .
```
Here $`D(s)>0`$, since a paid switch occurs with the younger age $`s`$
and contact requires $`p(u)D(s)\ge c`$. Solving for $`J(s)-D(s)`$
shows it is strictly negative, since the coefficient of $`L`$ times
$`r^2`$ is less than 1. But the coefficient of $`p(u)`$ in (12)
along that boundary is
```math
-D(s)+ar L +a(J(s)-D(s))<0.
```
This contradicts vanishing on an interval.

## 3. Cool-off and the boundary endpoints

Now the switch region in (11) is $`u\ge s`$. In addition to
$`r,Q`$ put
```math
B(v)=h_1(s,v)-S(s,v),\quad w(v)=F_0(v)+Q D(v)\quad(0\le v\le s),
\qquad X=B(s)-a,\quad Y=B(0)-a,\quad L=g-a .
```
Use $`w`$'s formula also beyond $`s`$. From (11) and (13), for $`y\ge s`$
```math
F_0(y)=F_0(0)+p(y)D(0)-c,\quad
D(y)=D(s)-K(p(y)-Q),\quad D_0=D(0),\quad K=D_0-J(0).       \tag{14}
```
Indeed the slope of $`F_1`$ is $`J(0)`$. We need no sign assumption on
$`K`$. Define
```math
W=\frac{D_0-aK}{1+b}+\frac{2arK}{2+b},\qquad x=-X/a.
```
For $`v\uparrow s`$, the derivative of $`B`$ is
```math
B'(s-)=-arW.                           \tag{15}
```
We justify this and the needed endpoint regularity. On $`0<v<s`$,
(12) says $`w'=a(g-B-rD)`$, extending to one-sided derivatives
by continuity. Integrating (10) to the boundary for $`0\le v\le s`$
gives, with $`z=e^{-(s-v)}`$,
```math
\begin{split}
D(v)&=a+z(B(s-v)-a),\\
F_0(v)&=w(s-v)-c-aL(s-v)+a(B(s-v)-a)(1-z).                \tag{16}
\end{split}
```
In particular $`D_0=a+rX>0`$ since $`0\le B\le a`$, and
$`D(s)=B(0)=a+Y`$. Formula (13) makes $`h_1(s,v)`$ continuously
differentiable up to the endpoints from within, by dominated convergence
(the derivatives of the sections are bounded with at most an exceptional
point at $`s`$). Thus $`B`$ is also. Formula (16) gives
$`F_0'(s-)=-w'(0+)+aL-aY=ar D_0`$.
Further, along $`u=s`$ for $`0<v<s`$, subtracting (12) from the
good equation and removing the older-coordinate derivative gives
```math
B'(v)=B(v)-a+ar(D(v)-J(v)).
```
Here the partial derivative in the older coordinate from the right
in (13) suffices, using the forward flow. At 0 this gives
$`B'(0+)=Y+arK`$, hence $`D'(s-)=Y-B'(0+)=-arK`$.
So both sections join (14) with their first derivatives.
Now in (13) at $`(s,s)`$ the slope in the younger belief from the
left is
```math
\int_0^\infty b e^{-(b+1)t}[D_0-p(s+t)K]dt
=\frac b{1+b}(D_0-aK)+\frac{b a r}{2+b}K .
```
Subtract $`D_0-QK`$ and multiply by $`ar`$ to get (15).

Three identities follow. First, (12) at the limiting corner gives
```math
L=X+r(a+Y+D_0-QK).                          \tag{17}
```
Second, substituting the affine sections in (13) at the corner,
```math
X=-\frac{aL}{2b}-\frac{a^2r^2 K}{2+b}.                     \tag{18}
```
Indeed the change in $`S`$ on the diagonal is
$`(a+Y+D_0-QK)j-Kj^2`$ with $`j=ar(1-e^{-t})`$. The first two
moments of $`1-e^{-t}`$ under the density $`be^{-bt}`$ are
$`1/(1+b)`$ and $`2/((1+b)(2+b))`$. Apply (17) and $`1+b+a=2`$.
Third,
```math
Y=r^2X-rQK-ar(1-r^2)W.                                    \tag{19}
```
For detail, (16) implies
```math
w(v)=w(s-v)-c-aL(s-v)+a(B(s-v)-a)-ar(D(v)-a)+Qa .
```
Differentiate and replace the two derivatives of $`w`$ by their
boundary equations. Evaluate at $`v=0+`$, using
$`D'(0+)=r(X-B'(s-))`$. This yields
$`(1-r^2)B'(s-)=X+(1+r)Y+2ra-L`$.
Use (15), (17) and $`D_0=a+rX`$ to obtain (19).
Eliminating $`Y,L`$ in (17)–(19) therefore gives
```math
\begin{split}
E x &=r[2D_0-a(1-r^2)(K+rW)]+2ab r^2K/(2+b),\\
E&=1+b-ar^2(1-r)>0 .                                      \tag{20}
\end{split}
```

## 4. A second-order obstruction

We compute the same curvature at the younger end of the boundary
in two ways. Let
```math
M=D_0/a+K-D'(0+)/a,\qquad N=(D_0-QK)/a+rK+W.
```
At the point $`(s,0)`$ the derivative of $`R`$ in the older age from
the switch side is $`-a^2r M`$. Indeed differentiate
$`ae^{-u}D(v)+F_0'(v)+p(u)D'(v)+a(h_1-S-g)`$ using (13).
This first-order expansion in $`u`$ is valid uniformly on the
waiting side as $`(u,v)\to(s,0)`$ with $`u<s`$. To see this for the
only nonexplicit term $`h_1`$, follow the flow a distance $`s-u`$ to
$`(s,v+s-u)`$. Use the integral of the continuous good right side
in (10) and the continuous derivative of $`h_1(s,\cdot)`$.
The first-order coefficient is the flow derivative less the younger
derivative, equal to $`arJ(0)`$ in the limit by (13).

Put $`u=s-\delta`$, $`v=0`$. Along the wait the difference
$`h_0-S`$ has flow derivative $`a(h_0-S)-R`$ and terminal value zero.
Since $`R(s,t)=0`$ for small $`t\ge0`$, integration gives
```math
F_0(s-\delta)-S(s-\delta,0)
=\int_0^\delta e^{-at} R(s-\delta+t,t)dt
=\tfrac12 a^2 r M\delta^2+o(\delta^2).
```
For the corresponding good section, extend its affine expression
from (14) below $`s`$. This extension equals the integral (13)
with $`S`$ along the whole ray, even for $`u<s`$, by affinity in
$`p(u)`$. The true good equation uses $`h_0`$ instead of $`S`$.
The difference is $`O(\delta^3)`$ since it is supported on the first
$`\delta`$ of that ray and the preceding integral bound is uniformly
$`O(\delta^2)`$ there. Therefore with a superscript + indicating
the affine extensions in belief,
```math
w(s-\delta)-w^+(s-\delta)
=\tfrac12(1-Q)a^2rM\delta^2+o(\delta^2).                 \tag{21}
```

Now compute (12) with the affine sections (14) extended in the
younger belief and (13) using those sections, denoting this expression
by $`R^+`$. At $`(s,s)`$ its younger derivative is $`-a^2rN`$.
In fact the three contributions from $`ar D'`$, $`(w^+)''`$
and the derivative of $`a(h_1^+-S^+)`$ are
$`-a^2 r^2 K,-ar(D_0-QK),-a^2rW`$.
Thus $`R^+(s,s-\delta)=a^2rN\delta+o(\delta)`$.
All undifferentiated differences of sections in (12) are
$`O(\delta^2)`$ by the preceding bounds, also under the integral.
As $`R(s,s-\delta)=0`$,
```math
(w-w^+)'(s-\delta)=-a^2rN\delta+o(\delta).
```
Integrating and comparing with (21) requires $`N=(1-Q)M`$.
Substituting $`D'(0+)=ar(-x+rW)`$ gives
```math
(1-r)(D_0-(1+b)K)+W+r(b+ar)(rW-x)=0.                     \tag{22}
```

Finally the Lipschitz and monotonicity bounds of the order proof imply
$`D(t)\ge D_0-a p(t)`$. Integration in $`J(0)`$ gives
```math
K\le \frac{D_0}{1+b}+\frac{b a^2}{(1+b)(2+b)},\qquad
a=D_0+arx.                             \tag{23}
```

Here is the exact sign certificate finishing the contradiction. Regard
$`D_0,K`$ as variables and replace $`x`$ by the linear form (20).
Let $`t=(1+b)(2+b)`$. Define two rows
```math
\begin{split}
f_0D_0+f_1K&=Et\,[\text{left side of (22)}],\\
h_0^*D_0+h_1^*K&=Et\,[(2+b)D_0-tK+ba(D_0+arx)] .
\end{split}
```
The second row is nonnegative by (23). The three polynomials
```math
-f_1,\quad -h_1^*,\quad f_1h_0^*-f_0h_1^*
```
are strictly positive. For a reproducible short proof by integer
arithmetic, for each polynomial $`P=\sum p_{ij}b^ir^j`$ of bidegree
$`(m,n)`$ form the array
```math
C_{su}=\sum_{i\le s,j\le u}
p_{ij}\binom{m-i}{s-i}\binom{n-j}{u-j},\qquad
0\le s\le m,\quad 0\le u\le n.
```
This is substitution of $`b=B/(1+B),r=R/(1+R)`$ followed by
multiplication by $`(1+B)^m(1+R)^n`$. The arrays have no negative
entries, as checked by [check_timing.py](checks/check_timing.py).

| Polynomial in order | Degrees | Positive entries | Sum |
|---|---|---:|---:|
| first | 4, 6 | 30 | 4834 |
| second | 6, 6 | 49 | 82920 |
| third | 9, 10 | 99 | 22675815 |

It follows that the first row multiplied by $`-h_1^*`$ is the
strictly positive determinant expression times $`D_0>0`$ plus the
second row times $`-f_1`$. This contradicts (22).

## 5. Exact class bound and example

For clarity about the supremum, here are exact integral expressions and
a compact upper bound. They also exclude limits of increasingly good
constant timers. Let $`z,y`$ be the two completed durations, older
first. Conditional on their values at a new entry the next duration is
```math
l=m(y)+I Z,\qquad
\Pr(I=1)=p(z+y+m(y)),\qquad Z\sim {\rm Exp}(b)
```
with $`Z`$ independent of $`I`$. This follows by waiting to the minimum
and testing the current state there. The next pair is $`(y,l)`$. Use
this transition to define
```math
A_s(m)= a+\frac{a\,\mathbb E p(z+y)-c}{a\,\mathbb E l},       \tag{24}
```
where expectations use its invariant probability on the support
$`z+y\ge s`$ (both durations at least $`s`$ for call-gapping).
The numerator is the expected net increase at a switch for the bonus
$`a x`$, whose drift plus reward is $`a`$.

Here are precise conventions and justification for (24). The expectation
of any bounded function of the pair equals the limit of the ordinary
iterated integrals starting at $`(s,s)`$. On any compact parameter
interval $`[s_0,s_1]\subset(0,\infty)`$, every one-step duration
law dominates the same subprobability
```math
p(s_0)b e^{-b l}\,1_{l>s_1}\,dl .
```
Two steps therefore minorize the product of that measure with itself.
Subtract this common measure and normalize the remainder. This proves
contraction in total variation by a factor at most
$`1-[p(s_0)e^{-bs_1}]^2`$ every two steps, giving a unique invariant
law (complete space of probabilities in total variation, and the
one-step image is again two-step invariant). Use the bounded conditional
mean $`m(y)+p(z+y+m(y))/b`$ for $`l`$. Each finite integral for
the functions in (24) depends continuously on $`s`$ by coupling with
common uniforms and exponentials, since the comparison with a uniform
is almost surely strict, and by dominated convergence. The convergence
is uniform on the compact interval and the denominator stays positive.
So (24) is continuous.

For a direct time-average justification, use the two-step kernel,
marking a block successful with the fixed minorization probability and
drawing its two durations from the normalized common measure on success.
The remaining kernel on failure is exactly the normalized difference.
The pair at the end of a successful block is then independent of the
past before that block. For bounded functions of the pre-block pair,
the ordinary regeneration strong law gives the invariant expectation
(the cycles have geometric lengths and independent identically
distributed starting draws). Equivalently, geometric mixing bounds the
variance of a sum of $`k`$ bounded observations by $`O(k)`$ by conditioning
at the earlier observation and summing the geometric covariances.
Chebyshev and Borel–Cantelli on square indices, then filling gaps by
boundedness, give the strong law for every bounded function used here,
including odd indices. Apply this to clipped durations as well, or
subtract their conditional means and use the martingale strong law
since second moments are bounded (sum the differences divided by
their indices in $`L^2`$, then use Kronecker's lemma). Thus durations
average to the stated mean, giving the count rate by inversion. The
same average of $`p(z+y)`$ holds at the random number of completed
visits. Counts divided by real time are uniformly bounded for large
time by the timer constraint. Taking expectations in the bonus identity
therefore proves (24).

As $`s\to\infty`$, the count rate is at most $`3/(as)`$ and
$`A_s\to a`$. As $`s\downarrow0`$, on every unit interval on which
all three channels are bad throughout, changes occur at least
$`\lfloor 1/(as)\rfloor-1`$ times. The probability tends, as the
interval start tends to infinity, to $`b^3e^{-3}`$. Hence the limit
of the timer reward is minus infinity. Zero gap itself, interpreted
as endless immediate changes when all are bad, is inadmissible.
A belief threshold at least $`a`$ gives staying after initialization.
By compactness, (11)–(23) and $`g>a`$, even the supremum including
staying is strictly below $`g`$.

For example, take $`a=1/2,c=1/8`$. The following **exact** bounds
use only (24), the operators of §§2–4 of the order proof, and maxima
over compact intervals. Define
```math
U=\max\left\{\frac{11}{20},       \max_{10^{-4}\le s\le 100,\ m\in\{(s-\cdot)^+,s\}}
A_s(m)\right\},\qquad
V=\lim_{j\to\infty}g_{1/j}.
```
Every competing constant timer earns at most $`U<V`$, and the
first-contact policy earns exactly $`V`$. For $`s>100`$ use the
count bound with net gain per change at most $`a^2-c`$. For
$`s<10^{-4}`$ use the all-bad bound with $`e^3<27`$ and gross
reward at most one. To check $`V>11/20`$ independently of the
strict comparison, every switch of call-gapping with $`s=1`$ has
success probability at least $`(1-e^{-2})/2>3/7`$, and its mean
real duration is at most $`a(1+a/b)=1`$. Formula (24) gives more
than $`1/2+3/14-1/8>11/20`$. The strict inequality for the compact
maximum was proved above. These bounds are symbolic, with a proof
of strict separation. No numerical estimate of the size of that
separation is used.
