# A subcubic simultaneous amplifier

**Theorem.** Take the simple unweighted graph $G$ on $`\{0,\ldots,127\}`$
with the following edges. Join 0 to 1. Take the two paths
$(0,2,3,\ldots,62)$ and $(0,65,66,\ldots,125)$. Add all three edges
within each of $`\{62,63,64\}`$ and $`\{125,126,127\}`$. Under uniform
single-mutant initialization, for **each** $`U\in\{\mathrm{Bd},\mathrm{dB}\}`$
and every $`1<r\le 1+1/330000`$,
```math
\rho^U_r(G)>\rho^U_r(K_{128}).
```
Both advantages also have strictly positive derivatives at 1. Every
nonzero vertex has a smaller neighbor, so this graph is connected.

## A quadratic barrier for fixation

Use the rules of Svoboda, Joshi, Tkadlec & Chatterjee,
[arXiv:2401.14914, Model, pp. 3–4](https://arxiv.org/pdf/2401.14914#page=3).
Write $n=128$, $s=r-1$, let $`x_v\in\{0,1\}`$ indicate a mutant,
and write $x^{v\gets u}$ for the state after $v$ copies $u$.
The following argument works on either graph. Let $d_v$ be the degree,
$p_v=\sum_{u\sim v}x_u/d_v$, and put $q_{vu}=0$ off edges. Define
```math
\begin{array}{c|ccc}
& q_{vu}\ (u\sim v) & w_v & R_{vu}(s,x)\\ \hline
\mathrm{Bd}&6/d_u&6/d_v&q_{vu}(1+s x_u)\\
\mathrm{dB}&6/d_v&d_v&q_{vu}(1+s x_u)/(1+s p_v).
\end{array}
```
The 6 is an arbitrary common rate scale. With $W=\sum_v w_v$ set
```math
L_s f(x)=\sum_{v,u}R_{vu}(s,x)[f(x^{v\gets u})-f(x)],\qquad
F(x)=\sum_v w_v x_v .
```
Dividing $L_s$ by the total rate gives the one-step expected increment.
Indeed, for Bd the total is $6(n+s\sum x_u)$ and for dB each target has
total 6, giving exactly the prescribed sampling laws.

Every mixed state can reach fixation by at most $n-1$ copies along
edges from the mutant set to its complement. For each fixed $s\ge0$
all those steps have positive probability. Finiteness gives a common
positive lower bound on the chance of absorption within $n$ steps from
any mixed state. Iterating proves almost sure absorption. If $f$ has
boundary values 0 and 1 at extinction and fixation, and $L_s f\ge0$,
then the fixation probability is at least $f$ pointwise. Indeed its
expectation at each step is at least its initial value, and bounded
convergence gives the assertion. The reversed inequality works as well.

Since $w_vq_{vu}=w_uq_{uv}$, $L_0F=0$. Write $L_s=L_0+sD_s$, using
continuous extension at zero. For Bd the extra rates in $D_s$ are
$q_{vu}x_u$. For dB they are $q_{vu}(x_u-p_v)/(1+s p_v)$. With
$X_{ij}=x_i(1-x_j)$ we have
```math
A(x)=D_0F(x)=\sum_{i,j}a_{ij}X_{ij},\qquad
a_{ij}=
\begin{cases}
w_j q_{ji}&\mathrm{Bd},\\
\sum_k w_k q_{ki}q_{kj}/6&\mathrm{dB}.
\end{cases}
```
Indeed the Bd expression uses $x_u^2=x_u$. For dB the contribution at
$v$ to $D_sF$ is $6w_v p_v(1-p_v)/(1+s p_v)$ by summing the extra
rates against $x_u-x_v$. Expanding at zero gives the displayed source.
Thus $A/(1+s)\le D_sF\le A$ for $s\ge0$.

Take a symmetric nonnegative table $h$ with zero diagonal and put
$H(x)=\sum_{i,j}h_{ij}X_{ij}$, using **ordered** pairs throughout.
If $\sum_j h_{vj}\le B w_v$, changing $x_v$ from 0 to 1 changes $H$ by
$\sum_j h_{vj}(1-2x_j)$, of absolute value at most $B w_v$. Consequently
```math
|D_s H|\le B D_s F.
```
For Bd this follows since the extra rates only copy mutants. For dB,
at fixed target $v$, both $H$ and $F$ have increments equal to their
respective 0-to-1 differences times $(x_u-x_v)$. Summing against the
extra rates gives the same nonnegative multiplier
$6p_v(1-p_v)/(1+s p_v)$ for both differences. This step also covers
targets with unanimous neighbors.

Write $t_i=\sum_u q_{iu}$. The coefficient of $X_{ij}$ for $i\ne j$
in $A+L_0H$ is
```math
e_{ij}=a_{ij}+\sum_k(q_{ki}h_{kj}+q_{kj}h_{ik})-(t_i+t_j)h_{ij}.
```
In fact, for $i\ne j$ a copy into $i$ replaces $X_{ij}$ by $X_{uj}$,
and a copy into $j$ replaces it by $X_{iu}$. Reindexing the incoming
terms gives this identity. Diagonal terms vanish identically.

If all $e_{ij}\ge0$, a lower bound on fixation is
```math
f_s=\frac1W\left(F+\frac{sH}{1+(B+1)s}\right).
```
It has the required boundary values. Multiplying $W L_s f_s$ by
$1+(B+1)s$ gives at least
$s[(1+s)D_sF-A]\ge0$. Conversely if all $e_{ij}\le0$ and $`Bs<1`$,
an upper bound is
```math
g_s=\frac1W\left(F+\frac{sH}{1-Bs}\right).
```
Here $(1-Bs)W L_s g_s\le s[D_sF-A]\le0$.

## Applying the bounds

For the complete graph, all $q$ on edges equal $`q_*=6/(n-1)`$, and
$w_v=w$ is constant. Put $c=1$ for Bd and $c=2$ for dB. Then
$`a_{ij}=wq_*(n-c)/(n-1)`$ off the diagonal (there are $n-2$ common
neighbors). Taking $h_{ij}=w(n-c)/(2(n-1))$ there gives $e_{ij}=0$,
since the net outgoing term is $`2q_* h_{ij}`$. We can use $B_K=64$.
Averaging a potential over singleton states gives average $F/W=1/n$
and average $H/W=\sum_{ij}h_{ij}/(nW)$, here $b=(n-c)/(2n)$.

For $G$ use $B=65$ and the first 128 rows (Bd) or last 128 rows (dB)
of [cert/H.txt](cert/H.txt), divided by $S=10^{10}$. The standalone
[checker](check.py) tests the graph, symmetry, diagonal, signs, all
row bounds and every off-diagonal scaled coefficient $Se_{ij}$ by
integer and rational arithmetic. Here are the results, with
$m=\sum_{ij}h_{ij}/(nW)$.

| Rule | $W$ | Range of $Se_{ij}$ | $m$ |
|---|---:|---:|---:|
| Bd | 384 | 39 to 61 | $30514697174953/61440000000000$ |
| dB | 258 | 42 to 60 | $8130208519609/16512000000000$ |

Thus $\rho(G)\ge 1/n+sm/(1+66s)$ while
$\rho(K_n)\le 1/n+sb/(1-64s)$. The affine expression
$m(1-64s)-b(1+66s)$ is decreasing and at $s=1/330000$ is still positive.
Its values there are respectively $467840444705813/1267200000000000000$
and $11909805199/30960000000000000$. This proves both strict inequalities.

At zero, fixation is $F/W$ by the same comparison. The finite mixed-state
transition matrix $P_s$ has entries rational and regular near zero. The
absorption bound gives $`\|P_0^n\|_\infty<1`$, so $I-P_0$ is invertible.
Solving the first-step equations by matrix inversion therefore gives
analytic fixation probabilities near zero. Taking right derivatives of
the bounds at equality gives an advantage derivative at least $m-b>0$
for each rule. No estimate of a Taylor remainder is used for the interval.

## Supplementary finite result

Use $G_\ell$ for the same construction with $\ell\ge0$ internal vertices
between the central hub and the attachment vertex of each triangle.
Thus $n=2\ell+8$ and $G=G_{60}$. Define
$\Delta_U(\ell)=(\rho^U(G_\ell)-\rho^U(K_n))'(1)$.
The bounds above work verbatim for any fixed connected simple graph of
order $n\ge2$, with any sufficiently large finite row bound $B$ and with
$B_K=n/2$. In particular the two possible signs of the residual certify
lower and upper bounds on the derivative by taking $s\downarrow0$.

For $\ell=0,\ldots,120,150,180,200,240,300$ the Bd advantage derivative is
positive and strictly decreasing **on this ordered list**. The dB
advantage derivative is negative through 46, positive from 47 on the
list, strictly increasing up to 103 and strictly decreasing thereafter
on the list. The Bd value exceeds the dB value through 89, and the dB
value is larger from 90 on this list. In particular $G_{47}$, of order
102, also answers the question, since strict derivative inequalities
and equality at 1 give an open interval for each rule, whose intersection
contains a common right neighborhood.

For the controls obtained by deleting the central leaf and using their
own orders $2\ell+7$ in the comparison, we checked every length 0 through
120. Bd has positive advantage derivative through 3 and negative from 4.
It decreases strictly through 12 and increases strictly thereafter on
this range. The dB derivative difference is negative through 4 and
positive from 5. It increases strictly through 15 and decreases strictly
thereafter on this range. Adding the leaf increases the Bd advantage
derivative and decreases the dB advantage derivative for every length
in this common range.

These finite comparisons use [survey/verify.py](survey/verify.py) and
[survey/test.py](survey/test.py) with [cert/survey.xz](cert/survey.xz).
The decoded file for each case gives the two lower tables followed by the
two upper tables (Bd then dB in each block), all scaled by $10^{13}$.
Both tables for each rule are symmetric, entrywise nonnegative with
zero diagonal, so each has some finite row bound. The verifier tests
$Se_{ij}>0$ in the lower tables and $`Se_{ij}<0`$ in the upper ones.
By symmetry it suffices to check $i>j$. It computes the corresponding
two values of $\sum h_{ij}/(nW)-(n-c)/(2n)$ and rounds them outward
to multiples of $10^{-9}$. The test script checks the transcript and
the claimed orderings using those enclosing intervals. The decoder
can be treated as an untrusted certificate generator.

## Reduction of the remaining length question

Here is a further identity useful for explaining what a uniform proof
would need. It is independent of the certificate computations. Write
$T_{ij}$ for expected meeting time of two independent continuous-time
walks jumping from $i$ to $u$ at rates $q_{iu}$, with $T_{ii}=0$.
The time is finite since, from each distinct pair, there is positive
probability of following a finite path to a meeting within a unit of
time. The minimum over the finitely many pairs is positive. Define
```math
(C T)_{ij}=\sum_u q_{iu}(T_{ij}-T_{uj})
+\sum_u q_{ju}(T_{ij}-T_{iu}),\qquad
\tau_i=1+2\sum_u q_{iu}T_{iu}.
```
Conditioning on the first jump gives $CT=1$ off the diagonal. The
restriction of $C$ to off-diagonal entries with zero boundary values
is invertible. A positive maximum of a homogeneous solution propagates
along any allowed jump, eventually reaching the zero diagonal, and
the same argument applies to its negative.

On ordered off-diagonal pairs solve $C^\top h=a$, setting $h_{ii}=0$.
Since $a$ is symmetric, uniqueness gives symmetry of $h$. Also $h\ge0$,
since the same negative-minimum argument shows $C^{-1}$ maps
nonnegative data to nonnegative solutions, and its transpose has
nonnegative entries too. Then $e_{ij}=0$ and both fixation bounds give
```math
nW\rho'(1)=\sum_{ij} h_{ij}=\sum_{ij}a_{ij}T_{ij}.
```
For Bd the last sum equals $M=\sum_{ij}w_i q_{ij}T_{ij}$. For dB,
multiplying $CT$ by $w_i q_{ij}$ and summing gives
```math
6W=12M-2\sum_{i,j,u}w_i q_{ij}q_{iu}T_{uj}
=12M-12\sum_{uj}a_{uj}T_{uj}.
```
Here there are no loops, all dB row sums are 6, and swapping $i,j$
using balance gives equal contributions from the two moving coordinates.
Since $2M=\sum_i w_i(\tau_i-1)$, subtraction of the appropriate
complete-graph derivative gives the same identity in both cases,
```math
2n\Delta_U=\frac{\sum_i w_i\tau_i}{W}-n .
```
Summing $CT$ over **all** pairs with weights $w_iw_j$ gives zero by
balance. Its diagonal entries are $1-\tau_i$, proving
$\sum_i w_i^2\tau_i=W^2$.

Let $o$ be the hub, $p$ the pendant and $t$ either triangle attachment
vertex. The two attachments have equal $\tau$ by reflection. For Bd,
$W=3n$ and all but these four vertices have $w=3$. Thus
$3\sum_i w_i\tau_i=W^2+2\tau_o+4\tau_t-18\tau_p$.
For dB, $W=2n+2$ and the ordinary weight is 2, giving
$2\sum_i w_i\tau_i=W^2-3\tau_o-6\tau_t+\tau_p$. In particular
```math
\boxed{\displaystyle
\Delta_{\rm Bd}=\frac{\tau_o+2\tau_t-9\tau_p}{9n^2},\qquad
2n\Delta_{\rm dB}=1+\frac{\tau_p-3\tau_o-6\tau_t}{4n+4}.}
```
Each formula uses its own walk rates. This reduction leaves a sign
problem for boundary meeting times as the two paths grow. No sign
claim for unsampled lengths follows here.
