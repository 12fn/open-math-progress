# Ocean exclusion proof and certificate

This is the finite part of [the proof](proof.md). The ocean data below are $(Y,v)=(T(c),T'(c))$, with the derivative in the coordinate increasing towards the nearest pole on **either** side. Use $p,D,B,S,h$ as in that proof. Here $H$ always denotes the regular polar mode of the [earlier proof](../climate-equilibria-one-insolation/proof.md). Put $i=0.4$, $s=0.94$ and
```math
P=P_Q,\quad P_f=fP-203/B,\qquad P_Q(x)=A_0+A_2x^2,\quad
A_2=-0.716Q/(B+6D),\quad A_0=(1.239Q+2DA_2)/B.
```
We prove four facts for the actual parameters.

* In a neighborhood of $`(Q_*,c)`$ a regular ocean has at most two crossings. Interior contacts are transverse.
* The only ocean at $`(Q_*,c)`$ with data $(-1,0)$ is the certified limiting ocean. All oceans for nearby parameters and data close to this pair belong to its smooth sheet.
* No global profile at $`(Q_*,c)`$ has a coast contact on either side of a coast, or a pole at threshold.
* The assertions include possible limits of sequences with fixed bounded land crossing count, as used in the compactness argument.

The computations are exact interval tests in [certify.py](certify.py). Only the quiet arithmetic and inequalities in this program, [constants.py](constants.py) for numerical constants, and the two imported base modules are used. Printed floating-point displays are for reading.

## Polar continuation

With $t=(1-x)/2$ the polar homogeneous equation is $(t(1-t)H_t)_t=(B/D)H$. The earlier proof gives the series for $H$ with $H(1)=1$, $H>0$, $`H'<0`$, $H''>0$ (primes in $x$). Set
```math
R(x)=\int_c^x\frac{du}{p(u)H(u)^2}.
```
This $R(x)$ is local notation distinct from the width constant. On a sea segment of fixed status,
```math
T=P_f+H(d+kR).
```
This follows from reduction of order. The logarithmically divergent second mode forces $k=0$ on the polar segment. At threshold let
```math
m_f(x)=\frac{-10-P_f(x)}{H(x)},\qquad
v_f(x)=P_f'(x)+H'(x)m_f(x).
```
Then $d+kR=m_f$ and the derivative is $v_f+k/(pH)$. At a switch from ice on the polar side to warmth on the equatorward side, $k$ increases (in the direction of continuation) by the signed quantity
```math
\kappa(x)=(i-s)p(HP'-H'P),\qquad
\kappa'(x)=(s-i)QS(x)H(x)/D>0,\qquad \kappa(1)=0 .
```
Indeed $k=p[H(T'-P_f')-H'(T-P_f)]$ and differentiation uses the homogeneous and particular equations. A switch the other way subtracts $\kappa$. Thus $`\kappa<0`$ away from the pole.

On a regular ocean with an icy polar segment, suppose the first threshold, moving in from the pole, is $r\in[c,1)$. Its derivative is $`v_i(r)<0`$. In fact the ice forcing relative to its threshold is $`g_i=iQS-203+10B<0`$ everywhere. A zero derivative at contact on an ice segment would give a positive second derivative on that side, which is impossible. The sign for a first crossing follows. Continue with the warm equation down to $c$, provisionally ignoring any further switch. Its coefficients and coastal data are
```math
k=\kappa(r),\quad d=m_s(r)-kR(r),\quad
Y=P_s(c)+H(c)d,\quad
v=P_s'(c)+H'(c)d+\frac{k}{p(c)H(c)} .\qquad\text{(6)}
```
The derivative for interval evaluation is
```math
d'(r)=-v_i(r)/H(r)-\kappa'(r)R(r).
```
Indeed $m_s'=-v_s/H$ and $v_s+\kappa/(pH)=v_i$. Write $W$ for this continuation.

For a warm polar segment, continue the regular warm equation, i.e. $k=0$ and $d=T(1)-P_s(1)\ge d_0=-10-P_s(1)$. The threshold pole itself starts warm. In a neighborhood of the pole $`g_s=sQS-203+10B<0`$, also $`g_i<0`$, so at a threshold pole the flux derivative is positive sufficiently near it for either prescription. Integrating from zero flux gives negative slope and strict warmth just inside. This also treats a limiting pole exactly at threshold.

The function $g_s$ has a single zero $x_0\in(0.87,1)$, is positive equatorward and negative poleward. Starting warm from the pole, or from a first ice crossing in $[x_0,1)$, the warm segment stays strictly warm down to $x_0$ (unless it starts just there). While warm there, $(aT')'=B(T+10)-g_s>0$, so the initially nonpositive flux becomes negative inwards. In the region $`x<x_0`$ a warm-side contact cannot have zero derivative because the second derivative would be negative. After a warm continuation crosses to negative $T+10$ moving inwards in this region, it would remain below threshold if the same equation were continued. Its flux at that crossing is positive and increases moving inwards while $T+10\le0$. Thus the provisional coastal value decides whether a second phase is needed. The argument covers equality at the coast, as well as an icy start whose first crossing lies below $x_0$. No internal tangencies are missed. Ice-side contacts are simple as above. These arguments also apply with weak sign constraints on the open pieces, by the same derivative tests.

## Finite range tests

The [earlier check](../climate-equilibria-one-insolation/check_limit.py) first verifies the limiting ocean and the forcing signs. For fixed $r$, $G=W(c)+1$ and $J_c=W'(c)$ are affine in $Q$. The base check proves existence and uniqueness in its small rectangle by solving $G=0$ for $q(r)$ and using strictly increasing $J_c(r,q(r))$. The new program brackets the same zero at
```math
0.61163255521298399103326435<r_*<0.61163255521298399103326436
```
by the two opposite signs and encloses $`Q_*=q(r_*)`$ over this bracket. It computes $\Phi_Q$ and $\Phi_y=a(c)(J_c)_r/G_r$ by the formulas in the main proof. All tests below use the resulting enclosure for $`Q_*`$.

We will exclude five **closed** rectangles of ocean data. Bounds in this table and in the program are exact rational numbers.

| index | temperature | derivative |
|---|---|---|
| 0 | $[33,36]$ | $[60,66]$ |
| 1 | $[-60,-53]$ | $[-100,-80]$ |
| 2 | $[-3.1,-2.7]$ | $[41,45]$ |
| 3 | $[-11.8,-11.3]$ | $[19,22]$ |
| 4 | $[-9.1,-8.8]$ | $[39,42]$ |

Here is the full logic of the tests.

1. For regular single-status oceans $v=P_f'(c)+(Y-P_f(c))H'(c)/H(c)$. The program tests this line over each relevant temperature interval for disjointness in derivative. It also bounds the derivatives at the two coast threshold values where applicable.
2. Test (6) on $c\le r\le r_{\max}=0.99999$ by bisection. On each accepted interval the data avoid all five rectangles. Either $r\le0.43$ and $Y'(r)>0$, or $Y>-10$, or $r>0.56$, $`-5<k<0`$ and $W(0.56)>-10$. The first alternative cannot give a return to $-10$ near $c$ if the derivative stays positive there. To make that implication explicit the program also checks positive derivative on the entire initial range $[c,0.43]$, and $Y(c)=-10$ for $r=c$ by construction. If the temperature enclosure contains $-1$, the program requires either $`0.58<r<0.65`$ with positive derivative or $`49.81<v<49.84`$. It verifies strict increase on the whole of $[0.58,0.65]$, so the former case at $Y=-1$ is exactly the known $`r_*`$.
3. On $[r_{\max},1)$ bound $H,H'$ by endpoint monotonicity and use $R\ge R(r_{\max})$. The upper bound on $d'$ is negative. Since $\kappa=O(1-r)$ and $R$ grows only logarithmically, $d\to d_0$. Thus $d_0\le d\le d(r_{\max})$, $\kappa(r_{\max})\le k\le0$. On that box $k>-5$, $W(0.56)>-10$ and $`Y<-10`$. This includes the limiting warm solution at the threshold pole, so for **every** warm polar solution the provisional temperature at $0.56$ is strictly above $-10$.
4. Whenever a warm continuation requires an ice segment, its switch at $z$ therefore has $`c\le z<0.56`$ and $-5\le k\le0$ in the incoming warm segment. On the outgoing ice segment set
   ```math
   k_{\rm ice}=k-\kappa(z),\qquad d_{\rm ice}=m_i(z)-k_{\rm ice} R(z).
   ```
   Evaluate the last two expressions for the data in (6) using these coefficients and $P_i$ in place of $P_s$. On the whole rectangle of $(z,k)$ the tests give $v>0$ and avoidance of all five forbidden rectangles. The positive derivative suffices to guarantee that the ice continuation is strictly icy down to the coast when $z>c$. Otherwise at a first return moving inwards the derivative would be negative. At and above the threshold the provisional ice equation has strictly positive flux derivative, so that negative derivative would stay negative moving further inwards, contradicting $v>0$. Thus there are no more crossings. For a switch at $z=c$ the derivative lies in $(73.9,75.56)$ by evaluating $v_s(c)+k/(p(c)H(c))$.

In particular, the only route to $(-1,0)$ is (6) at $`r_*`$. For the single-status warm line at $-1$ the derivative lies in $(57.733,57.734)$. The local graph is therefore exhaustive. Here are details on uniformity. All domain splits for $r$ and $z$ use finitely many closed intervals with strict test margins. The initial positive derivative and the bound on the final icy derivative extend a small distance past $c$ by continuity. For a changed coast, use the same formulas with reference point equal to that coast, or just evaluate the continued solutions at the changed point. The tail estimates at $1$ persist by their strict margins and uniform logarithmic bound. On the remaining compact interval outside the initial range, a provisional return $Y\le-10$ still requires $r>0.56$, $k>-5$ and $W(0.56)>-10$. This follows also by taking a converging subsequence of contrary parameters and $r$ in the compact interval, since the limiting tests give these strict inequalities there. The regular warm solution with minimum allowed polar value retains $W(0.56)>-10$. The sign and crossing arguments therefore hold uniformly. If ocean data tend to $(-1,0)$ at the distinguished parameters, an ice terminal segment is impossible and the warm regular line is excluded by continuity. The remaining $r$ cannot tend to $1$ by the tail test. Every subsequential limit is $`r_*`$ by (6). The base implicit function theorem now gives the required unique sheet.


## Exceptional data and the opposite coast

Reflect if necessary and start at the left coast. Use minus the ocean derivative as the initial derivative in the global $x$ coordinate. The following list covers all possible exceptional data.

| index | reason | $Y$ | outward derivative at starting coast |
|---|---|---|---|
| 0 | sea threshold, regular ice | $-10$ | $v_i(c)$ |
| 1 | sea threshold, warm approach or regular warm | $-10$ | $[73.9,75.56]$ |
| 2 | land threshold, one switch in (6) away from $`r_*`$ | $-1$ | $[49.81,49.84]$ |
| 3 | land threshold, regular warm | $-1$ | $[57.733,57.734]$ |
| 4 | pole at sea threshold | see below | see below |

The omitted limiting data $(-1,0)$ cannot start a land profile by the energy bound. For index 4 the warm solution with $d=d_0,k=0$ crosses at $`0.5556818884<z<0.5556818885`$, by the checked temperature signs and the uniqueness of the inward warm-to-ice crossing. The second-segment formula evaluated on this bracket supplies both data. For index 0 the checker uses the direct enclosure of $v_i(c)$.

For indices 1 through 4 propagate the icy land equation across the entire continent. For 2 and 3 the initial derivative into land is strictly negative. For 0 propagate the icy equation to its first zero relative to $-1$, bracketed by opposite signs on $[-0.2574,-0.25737]$, then propagate the warm land equation. For every index the program encloses the data at the opposite coast **strictly inside the corresponding forbidden rectangle**. In particular the signs used in these propagations are valid. Each linear segment has endpoint values with the required weak sign, and strict sign of the right side of the equation relative to the threshold. A nonpositive interior minimum for the warm prescription or nonnegative maximum for ice is impossible by the equation. This proves strict signs, including on the first icy segment in index 0, and simple crossings by the contact tests. The propagation is unique and no ocean can match the opposite data. This proves the exclusion of exceptional contacts.

The compactness argument in [proof.md](proof.md) uses limits with weak signs on possibly shortened pieces. After deleting zero-length pieces, the regular singular endpoint admits only the regular solution on the last surviving piece, since the independent homogeneous solution diverges. At a threshold pole the flux argument forces the warm prescription, including when approached by icy caps. The preceding classification therefore applies directly to these limits. It does not assume strict gaps at the poles or coasts in advance.

## Arithmetic details

Run from this directory with Python 3 and the standard library.

~~~sh
python3 -B certify.py
python3 -B constants.py
~~~

The imported [bounds.py](../climate-equilibria-one-insolation/bounds.py) uses integer endpoints on a grid of step $10^{-32}$, outward rounding, and checked bounds for the power series. The derivation and tail proof appear under “Basis and arithmetic” in the [earlier proof](../climate-equilibria-one-insolation/proof.md). All sign, inclusion and separation tests use integers. Real intervals in the two new programs are built from exact integers or rational strings. Branching in the adaptive checks splits a closed interval into two closed halves with common endpoint. Failure to verify stops the program. The displayed floating-point approximations are unused in decisions.

**Land propagation.** With $E,H$ as in the earlier proof, $K=p(E'H-EH')>0$. Given residual data $y,v$ after subtracting $P_f,P_f'$ at a starting point, the two homogeneous coefficients are
```math
\frac pK(vH-yH',\ yE'-vE).
```
The program evaluates them at the starting point and adds the particular solution back at the final point. Negative $x$ is allowed here since $x^2$ and $(1-x)/2$ remain in the verified argument range.

**Second polar mode.** Define $Z=H\log t+U$, with $U=\sum u_j t^j$, $u_0=0$. Substituting in the equation gives, with $h_j$ the coefficients of $H$,
```math
j^2u_j=(j(j-1)+B/D)u_{j-1}+(2j-1)h_{j-1}-2jh_j .
```
Indeed applying the homogeneous operator in $t$ to $H\log t$ leaves $2(1-t)H_t-H$. The Wronskian gives $(Z/H)'=-2/(pH^2)$ in $x$, the constant following by the logarithmic asymptotic at $1$. Thus $R=((Z/H)(c)-(Z/H)(x))/2$. The program uses monotonicity of $H,H'$ and $Z/H$ for endpoint interval evaluation. The value at $x=1$ is handled separately using $H(1)=1$, $H'(1)=-B/(2D)$.

The short expansions keep indices $0$ to $99$ at $`0<t\le0.31`$. The code checks $h_j\le100$ through index 99, and the ratios beyond are below one. It checks $|u_{99}|\le1000$, after which the recursion preserves that bound because
```math
(j(j-1)+B/D)1000+400j\le1000j^2\qquad(j\ge100).
```
The code checks by rational comparison that $`1000\sum_{j\ge100}j(0.31)^{j-1}<10^{-32}`$, covering the series and required derivatives. The signed $U$ tail gets a symmetric grid unit. For the logarithm, multiply by a power of two to reduce to $`0.9999<x<2.0001`$, put $v=(x-1)/(x+1)$, and sum $2\sum_{j=0}^{39}v^{2j+1}/(2j+1)$. Here $`|v|<0.334`$ and $`2(0.334)^{81}/(1-0.334^2)<10^{-32}`$. The same formula supplies $\log 2$. The reduction is only called away from $t=0$. In (6) interval enclosures of $d,k$ use midpoint values plus the interval derivative times displacement, by the mean value theorem. The program takes the formula for $`d'(r)`$ from the derivation above and does not test it separately.

**Constants.** In [constants.py](constants.py), cubing the integer root candidates verifies both bounds for positive cube roots. For $f=d^2/a$, the logarithm is
```math
\log f=(-\log a+2\log b_++2\log b_- -2\log(b_++b_-))/3 .
```
Every argument is an even quadratic $u$ with $u'=xu''$. Thus the program evaluates $f''=f((\log f)''+((\log f)')^2)$ by interval arithmetic. On each of 512 equal cells of length $h$ use $h f(\text{midpoint})+h^3 f''(\text{cell})/24$, enclosing the integral by Taylor's theorem integrated on both half cells. The signed land contribution to the mean in the main proof uses direct interval integration on the same cells. The final comparisons use rational bounds for all reported constants.


## Optional finite profile validation

[samples.py](samples.py) validates four even profiles at $`Q_*`$ and eight coast contacts. Run with `python3 -B samples.py`. It takes guesses from the floating-point solver and makes two approximate Newton corrections. The correctness of the guesses, corrections and approximate inverse is irrelevant to the final interval tests.

At fixed $`Q_*`$ the unknowns are the ordered $m$ land edges and one sea edge, all in the positive hemisphere. There is a fixed coast between the land and sea edges. For a coast contact of index $n=m$ or $m+1$ use $n-1$ interior land edges, the sea edge and $Q$ as unknowns, now imposing $T(c)=-1$ as well. The land fractions alternate from the indicated central sign, followed by warm and then icy ocean. Evaluate temperature and the edge columns of its Jacobian by the cutoff formulas proved in [the earlier proof, Theorem 1](../climate-equilibria-one-insolation/proof.md). More explicitly, at each join $z_j$, coast included, write $\Delta_j=f_j-f_{j+1}$ for the incoming minus outgoing fraction. The homogeneous coefficients contributed are
```math
u_j=\Delta_j p(PH'-P'H)/K,\qquad v_j=\Delta_j p(PE'-P'E)/K
```
at that join. At $z_i$ use $P_{f_i}$ plus $`E\sum_{j\ge i}u_j+H\sum_{j<i}v_j`$ and its spatial derivative with coefficients held fixed. The column for a movable edge $j$ at evaluation $i$ is
```math
\mathbf1_{i=j}T'(z_i)+\frac{\Delta_j Q S(z_j)}{D K}
E(\min(z_i,z_j))H(\max(z_i,z_j)).
```
At fixed joins the extra $Q$ column is $(T(z_i)+203/B)/Q$ by linearity. The program forms the vector $F$ of threshold residuals and this Jacobian $J$.

For center $x$, box $X$ of maximum-norm radius $\rho=10^{-17}$, and grid matrix $A$ from the [earlier inverse routine](../climate-equilibria-one-insolation/check_297.py), each row satisfies
```math
|(A F(x))_i|+\rho\sum_j\sup_X |(I-AJ)_{ij}|<\rho .
```
The arithmetic clears grid denominators, with the Jacobian row sum bounding the Lipschitz constant of $x\mapsto x-AF(x)$ strictly below one. Thus this map contracts the box into itself and $A$ is invertible since $AJ$ is invertible at the center. At fixed forcing the test encloses the exact $`Q_*`$ throughout. All boxes stay strictly ordered with sea edge below $0.87$ and $`297<Q<298`$. The equatorial, coastal and edge signs follow by the explicit endpoint checks, the contact equation when applicable, and the strict sign and polar maximum arguments of the earlier proof. Even with a zero at the coast, the land arc ending there has strict sign on its interior. Rounding to eight decimal places is tested by strict grid inequalities.

The contact separations check two actual zeros of the coast condition, one on each side of $`Q_*`$. They do not certify continuation between those contacts or absence of additional profiles at these particular finite indices. The large-index theorem handles such issues asymptotically.

