# Many ice bands in a diffusive model with two freezing temperatures

## Result and conventions

Use the dimensional model of [Samuelsberg and Jakobsen](https://npg.copernicus.org/articles/32/23/2025/), Table 1 and (34), as in the [earlier proof](../climate-equilibria-one-insolation/proof.md). The independent variable $x=\cos\theta$ runs from $-1$ to $1$. Put
```math
p=1-x^2,\quad B=2.09,\quad D=0.208B,\quad a=Dp,\quad
S=1.239-0.716x^2,\quad c=\sin(\pi/8).
```
We solve
```math
-(aT')'+BT=Q f S-203 .
```
Land occupies $[-c,c]$ unless displaced. The threshold $h$ is $-1$ on land and $-10$ at sea. The absorbed fraction $f$ is $0.4$ below threshold, and above it is $0.7$ on land and $0.94$ at sea. All model decimals are exact. Units are degrees Celsius and $`\mathrm{W\,m^{-2}}`$. Solutions are regular at both poles with zero flux, continuous with continuous flux, solving the respective equations on the open pieces, as in the earlier proof. We allow isolated threshold contacts, including at coasts, with their point values in the forcing irrelevant. No intermediate forcing on an interval at threshold is allowed. We count temperature profiles. No stability restriction is made.

Use $N$ for the number of land crossings in the **open whole continent**. For even profiles write $m=N/2$, the land crossings per hemisphere. This is the count $m$ used on the earlier page. Write $\sigma=\pm1$ for warm and icy respectively. A *type* for large $N$ specifies $N$ and the sign on the first land segment from the left. At a coast contact the sign is taken just inside land.

**Theorem.** For the symmetric continent there is a fixed neighborhood of $`Q_*=297.39119482385\ldots`$ with the following properties.

1. For every sufficiently large $N$, each of the two types occurs on one interval of insolation in the neighborhood. There is exactly one profile of that type at every interior parameter of its interval. It has no coast contact. Outside the closure there is none. The endpoints are
   ```math
   Q_* - R/N+O(N^{-2}),\qquad Q_*+R/N+O(N^{-2}),\qquad R=18.2193732\ldots .
   ```
   More precisely these are the intervals **without** coast contact. A profile with a land contact is obtained at an endpoint by retaining the adjacent arc up to its zero. To count its type, omit the boundary zero and use the interior sign, as detailed below.
2. For even $N=2m$ both profiles are even, one per equatorial sign $\sigma$. Their individual intervals have length $R/m+O(m^{-3})$. Uniformly along either branch,
   ```math
   m^2|T(0)+1|=A_\sigma+O(m^{-1}),\qquad
   A_+=2.1975856\ldots,\quad A_-=2.3410638\ldots .
   ```
   At $`Q_*`$ the error improves to $O(m^{-2})$. For odd $N$ the two profiles are distinct reflections of one another. They too have an explicit central asymptotic at $`Q_*`$.
3. In particular for any fixed $`0<\eta<R`$ and all large $N$, there are exactly two profiles with that $N$ whenever $`N|Q-Q_*|\le R-\eta`$, and none for $`N|Q-Q_*|\ge R+\eta`$ in the neighborhood. Every large-$`N`$ profile has just one ocean crossing on each side. At $`Q_*`$ the set of **all** equilibria, including asymmetric ones, is countably infinite. The subset with bounded $N$ is finite. At every other $Q$ in the neighborhood the total is finite.
4. A small displacement cuts off the family. The precise local statement and a sharp leading ceiling appear below.

For a count by actual connected icy components on the continent, include components adjacent to the coasts. With $j$ such components and both ends warm, $N=2j$. With both icy, $N=2j-2$. With opposite ends, $N=2j-1$. Thus for large $j$ there are four such equilibria at $`Q_*`$, two even and one reflected pair. Each interval has leading width $R/j$. For the even ones $j^2|T(0)+1|$ has the same limits as for $m$, with the equatorial sign determined by parity and the end sign. For an even solution the number of icy components on a closed hemisphere of land is $\lceil m/2\rceil$ for a warm start and $\lfloor m/2\rfloor+1$ for an icy start. Equivalently just count the negative signs among the $m+1$ alternating signs.

### Hypotheses and ingredients

The land proof works on any compact interval with the smooth sign assumptions below. In the centered case assume reflection symmetry of the coefficients. For the outer regions we use the following conditions, checked for the stated model in [ocean.md](ocean.md).

* With $b$ the absolute latitude coordinate of the coast (here an $x$ coordinate), the flux **towards the pole**, meaning $`a\,dT/d|x|`$, of the ocean is a smooth graph $\Phi(y,Q,b)$ near $`(0,Q_*,c)`$, where $y=T-h_{\rm land}$ at the coast. The graph gives a unique ocean there for small flux and small $y$, including for all nearby parameters. $`\Phi(0,Q_*,c)=0`$ and $`P_*=\Phi_Q(0,Q_*,c)>0`$. A negative derivative works with reversed parameter orientation and absolute values in widths. For the local construction alone it suffices to have a single such sheet, without the exclusion of others.
* For the total-count argument use analytic phase equations and analytic regular pole shoots, unique continuation at simple crossings, uniform boundedness and compactness for bounded land counts, and absence at $`Q_*`$ of any bounded-count solution with threshold at a pole or either side of a coast. Interior contacts must be transverse and the outer crossings locally finite and persistent for the bounded-count limits. Precise verification is given below. These extra hypotheses are unnecessary for the branch asymptotics.
* For the displacement conclusion use the same outer law on both sides and $`\Phi_b(0,Q_*,c)\ne0`$. Write the resulting speed of change of the critical forcing as $`V=-\Phi_b/P_*`$. The formulas below take $V>0$ as in this model. For $`V<0`$ exchange the two sides and use $|V|$ in the cutoff and length formulas.

The [earlier proof](../climate-equilibria-one-insolation/proof.md), Theorem 2 and its limiting ocean certificate, locates the sheet. From the warm sea continuation $W$ of an icy polar cap starting at $r$ it computes $G=W(c)+1$, $J_c=W'(c)$ and $G_r>0$. At the common zero $`(r_*,Q_*)`$ we use
```math
\Phi(y,Q,b)=a(b)W'(b;r,Q),\qquad W(b;r,Q)+1=y,\qquad
P_*=a(c)\left((J_c)_Q-(J_c)_r G_Q/G_r\right).
```
The smooth dependence on $b$ follows from the same implicit function theorem. The new checks rule out all competing sheets close to the required data. The total-count proof uses a further set of exclusion tests.

## Land calculation

Write $y=T-h$, $w=a y'$, with
```math
y'=w/a,\qquad w'=B y-\sigma b_\sigma,\qquad \sigma=\mathrm{sign}\,y.
```
On the whole land interval (containing $0$) and slightly beyond assume smooth coefficients in position and the forcing parameter $Q$ near $`Q_*`$, with $a,b_+,b_->0$ and $B\ge0$. For this model $b_+=0.7QS-203+B$ and $b_-=203-B-0.4QS$, strictly positive near the stated parameters. Let $E$ solve $(aE')'=BE$ with data $E(0)=1,E'(0)=0$, so $E\ge1$ by integration up to any first zero. Set
```math
dt=dx/(a E^2),\quad t(0)=0,\quad u=y/E,\quad
F_\sigma=aE^3 b_\sigma,\quad H=1/F_++1/F_- .
```
Then $u_t=Ew-aE'y$ and $u_{tt}=-\sigma F_\sigma(t)$. Here $H$ is local notation unrelated to the polar solution in the earlier proof.

At a zero with outgoing speed $v>0$ and sign $\sigma$, the arc length $l$ in $t$ solves
```math
v=l\int_0^1(1-s)F_\sigma(t+sl)\,ds .
```
The positive short solution is smooth up to $v=0$ by the implicit function theorem. Strict concavity after multiplying by $\sigma$ gives a single next zero. Its speed is $`l\int_0^1 s F_\sigma(t+sl)\,ds`$. Hence
```math
l=2v/F_\sigma+O(v^2),\qquad
v_{new}=v+\tfrac23 v^2 F_\sigma'/F_\sigma^2+O(v^3)
```
(prime here means time derivative). Remainders throughout the local map calculations have smooth bounded coefficients on compact sets after removing the indicated powers, by Taylor's formula. For **two** consecutive arcs this gives
```math
\Delta t=2vH+O(v^2),\qquad \Delta v=-\tfrac23 v^2 H'+O(v^3).
```
In coordinates $z=\int_0^t H^{-2/3}dt$, $k=vH^{1/3}$, the pair map is
```math
\Delta z=2k+O(k^2),\qquad \Delta k=O(k^3).
```
In particular the frequency integral and the conversion of speed to physical flux are independent of the auxiliary homogeneous solution. With
```math
d(x,Q)=\left(\frac{a}{1/b_++1/b_-}\right)^{1/3},
\qquad L(Q)=\int_0^c \frac{d^2}{a}\,dx ,
```
we have $z(c)=L$ and $|w|=dk$ at a crossing.

### All many-crossing trajectories have small energy

In the straightened coordinates the continuous energy
```math
\mathcal E=u_t^2/2+F_\sigma |u|
```
satisfies $|\mathcal E_t|\le C\mathcal E$ on every arc. Hence all its values are comparable with uniform constants on the fixed interval and small extensions. The estimate integrates across zeros by continuity. More explicitly the potential is $F_+\max(u,0)+F_-\max(-u,0)$, so the energy is absolutely continuous and the estimate holds almost everywhere, including on the zero set where $u_t=0$ almost everywhere on that set. Grönwall in both directions gives the comparison. It excludes zero energy anywhere for a nontrivial solution. Conversely positive initial energy gives unique propagation. Indeed linear continuation up to a zero gives a speed bounded below by a constant times the initial square root of energy, and alternating speeds and bounded acceleration preclude accumulation. A solution cannot be identically at threshold on land.

Write $\epsilon$ for this initial square root. Full arcs have duration between fixed positive multiples of $\epsilon$, by the two speed bounds and the bounds on acceleration. Even initial and final partial arcs have duration at most $C\epsilon$, since the signed acceleration has magnitude bounded below and $|u_t|\le C\epsilon$. Consequently for $N$ large,
```math
\epsilon\asymp 1/N,\qquad |y|=O(N^{-2}),\qquad |w|=O(N^{-1}).
```
For bounded $N$ energy is bounded away from zero. The assertions are uniform for sufficiently small changes of coast positions and $Q$. In particular every high-count match must use the specified ocean sheet after restriction to a fixed neighborhood of the distinguished parameters. In the centered case the nonzero flux derivative forces $`|Q-Q_*|=O(N^{-1})`$.

### Turning points and accuracy of the phase

Call $u_t=0$ a turn. Each full arc between two zeros has exactly one turn by strict signed concavity. Use the signed parameter $k$ at a turn of sign $\sigma$ by setting
```math
|u|=\frac{k^2}{2F_\sigma H^{2/3}},\quad
\theta_\sigma=\frac{1/F_\sigma}{H},\quad
M_\sigma(x)=\frac{d^2}{2a b_\sigma}.
```
Positive $k$ means propagation to the right. The next zero is at $z+\theta_\sigma k+O(k^2)$, with its crossing parameter equal to $k+O(k^2)$. Indeed the signed time to it is $l$ given by
```math
|u|=l^2\int_0^1(1-s)F_\sigma(t+sl)\,ds .
```
Taking the square root with the sign of $k$ gives a smooth equation with nonzero derivative in $l$ at zero and $l=k/(F_\sigma H^{1/3})+O(k^2)$. The crossing parameter for signed time is $`H(t+l)^{1/3}\int_0^l F_\sigma(t+s)\,ds`$. These formulas are smooth also for negative $k$, then describing the preceding zero and the signed speed. From zero to turn solve the analogous speed integral for time with the other sign's force. The terminal height is the integral of velocity and equals the squared incoming speed times a smooth positive factor, with leading factor $1/(2F_{-\sigma})$. This gives a smooth signed turn parameter. Since $\theta_++\theta_-=1$, one turn step gives
```math
z'=z+k+O(k^2),\qquad k'=k+O(k^2).
```

A pair of turn steps has the more accurate form
```math
z'=z+2k+O(k^3),\qquad k'=k+O(k^4).\qquad\text{(1)}
```
To see this, conjugate by the turn-to-next-zero map just derived, which is a local diffeomorphism up to and through $k=0$. The two-zero map already gives $z'=z+2k+O(k^2)$, $k'=k+O(k^3)$ in turn coordinates too. In the second component this uses that the conjugacy has second component $k+C(z)k^2+O(k^3)$, with $z$ changing by $O(k)$. If the indicated quadratic and cubic coefficients in the turn pair are $A(z),B_1(z)$ respectively, its inverse has coefficients $-A,-B_1$ after replacing the linear displacement by $-2k$. But this inverse is exactly conjugation of the pair by $(z,k)\mapsto(z,-k)$, by traversing the same two arcs backwards from rest. That conjugation gives coefficients $A,B_1$, proving both vanish. Moreover the individual step has $k'=k+O(k^3)$. If its quadratic coefficients for the two departure signs are $a_+,a_-$, their sum vanishes by (1). The inverse of a step from $+$ is a step from $-$ conjugated by the same sign flip of $k$, so $-a_+=-a_-$ and both vanish. All expansions are for smooth maps with the parameter $Q$ included.

For $k=K/N$ in a compact positive rescaled range, $j\le N$ turn steps therefore give
```math
z_j=z_0+j k+O(N^{-2}),\qquad
k_j=k+O(N^{-3}).\qquad\text{(2)}
```
These errors hold in $C^1$ with respect to $(z_0,K,Q)$ on ranges where the leading path stays in the extended interval. Indeed in $(z,K)$ a pair differs from $(z+2K/N,K)$ by $O(N^{-3})$ with first derivatives. Including $Q$ as a constant coordinate the derivative norm is at most $1+C/N$. Derivatives of all iterates are uniformly bounded by the product estimate. Summing the errors transported by the bounded powers of the linear shear gives $O(N^{-2})$ in value and first derivative. One extra step has $O(N^{-2})$ position and $O(N^{-2})$ rescaled speed errors. These estimates first apply up to any exit from a slightly larger compact range and then exclude that exit for paths with a fixed buffer. For actual solutions the energy bounds already provide the compact ranges, and the same value estimates apply.

### Two ends of the continent

Allow left coordinate $-b_L$ and right coordinate $b_R$ close to $-c,c$. Set
```math
Z_L=z(-b_L),\quad Z_R=z(b_R),\quad
\Lambda=Z_R-Z_L,\qquad R=\frac{2L(Q_*)\,d(c,Q_*)}{P_*}.
```
Here and below arguments $Q$ may be suppressed. Define $q(b)$ by $\Phi(0,q(b),b)=0$ and set $q_i=q(b_i)$ for $i=L,R$. Any match has
```math
|Q-q_i|\le C/N .
```
Let $\sigma_L$ be the first land sign and $\sigma_R=(-1)^N\sigma_L$. Extend the two partial arcs at the coasts to full land arcs using the land equations. The extension is possible in the fixed buffer since $|u_t|=O(1/N)$ and the acceleration towards zero is bounded away from zero. Thus the missing parts have duration $O(1/N)$. There are $N$ turn steps from the turn of the first arc to that of the last. Use a coordinate $s$ along any such end arc, linear in $z$ between its two zeros, from $-1$ to $1$. If its turn data are $(z_j,k_j)$, then at coordinate $s$
```math
\begin{aligned}
z_{\rm end}&=z_j+\theta_\sigma s k_j+O(k_j^2),\\
y_{\rm end}&=\sigma M_\sigma (1-s^2)k_j^2+O(k_j^3),\\
w_{\rm end}&=-\sigma d s k_j+O(k_j^2).
\end{aligned}\qquad\text{(3)}
```
Indeed the zero locations have the opposite leading displacements from the turn. Taylor expansion about rest with acceleration $-\sigma F_\sigma$ gives these formulas, using $w=(u_t+aE'y)/E$. Coefficients can be evaluated at the turn or at the end at this order. The expansions are smooth with uniform derivatives on any fixed bounded $s$ range, using the same forced arc analytically or smoothly extended beyond its zeros. The physical range is $`-1<s<1`$. The exact turn can differ from $s=0$ by $O(k_j)$.

First prescribe $s_L,s_R$. With $k=K/N$, solve the position conditions in (3) for $z_0,K$. The map to the two end positions is
```math
(z_0,z_0+K)+O_{C^1}(N^{-1})
```
by (2). Thus there is exactly one solution near $(Z_L,\Lambda)$, differing by $O_{C^1}(1/N)$ in $(s_L,s_R,Q,b_L,b_R)$. For clarity, choose a small fixed closed ball around the leading solution within the extended domain. If $M(z_0,K)=(z_0,z_0+K)$ and $E_N$ denotes the error, iterate $M^{-1}((Z_L,Z_R)-E_N(z_0,K))$. This defines a contraction mapping the ball inside itself, with derivative norm $O(1/N)$. Implicit differentiation gives the derivative assertion. Every physical solution must be in that ball by the energy bounds, (2) and (3).

Now use $`\lambda=N(Q-Q_*)`$ and $`\mu_i=N(q_i-Q_*)`$. Initially take these in any fixed bounded ranges with $b_i-c=O(1/N)$, including the centered case. Match $w_L=-\Phi(y_L,Q,b_L)$ and $w_R=\Phi(y_R,Q,b_R)$. Multiply by $N$ and use (2) and (3). The equations have the form
```math
s_L=\sigma_L(\lambda-\mu_L)/R+O_{C^1}(N^{-1}),\qquad
s_R=-\sigma_R(\lambda-\mu_R)/R+O_{C^1}(N^{-1}).\qquad\text{(4)}
```
The errors here are functions of $s_L,s_R,\lambda$ and the bounded rescaled coast offsets $N(b_i-c)$, with the stated derivatives by Taylor expansion of $\Phi$. In particular $`N\Phi(0,Q,b_i)=P_*(\lambda-\mu_i)+O_{C^1}(N^{-1})`$ and the $y$ correction is $O_{C^1}(1/N)$. The same contraction argument on a fixed ball about the leading pair solves (4) uniquely, with the stated errors also after substitution. Use an extended arc range large enough to include those balls. All physical pairs lie there for large $N$.

Both coordinates are strictly monotone in $\lambda$, with the signs of their leading slopes. Their simultaneous physical range is the intersection of two open intervals with respective endpoints
```math
\mu_i-R+O(1/N),\qquad \mu_i+R+O(1/N).\qquad\text{(5)}
```
Indeed one may choose a fixed $\lambda$ range containing the a priori bound and all those endpoints with a margin. Conversely every physical pair gives a true solution with the prescribed $N$ and signs by concatenation of the arcs and the unique oceans. This proves the interval and count claims for the centered case. Reflection fixes each even-$`N`$ type, so uniqueness gives evenness. For odd $N$ reflection swaps the two types and their intervals coincide.

For endpoints use the closed phase square. Every solution with a coast contact can also be represented by counting each such zero as a crossing and including an arc of zero occupied length beyond it, then taking the corresponding phase endpoint. Equivalently one can retain just the interior arcs, with $s_L=-1$ for contact at the left, $s_R=1$ at the right. Thus with the **open** crossing count fixed, allow $`-1\le s_L<1`$ and $`-1<s_R\le1`$ exactly. Other phase endpoints are assigned to the type obtained by deleting the zero-length arcs. This also handles simultaneous contacts. There are at most two profiles at each fixed sufficiently large open count and parameter. Contact conventions do not affect the interval lengths or inner count.


### Explicit central amplitudes and interval lengths

When omitted in a limiting constant, $`Q=Q_*`$. Put $`L=L(Q_*)`$. An even profile has a turn at $0$, where $E=1$ and $E'=0$. Use $k$ at that turn. Equations (2) and (3) on the half interval give $L(Q)=mk+O(k)$, and the exact central height is $|y(0)|=M_\sigma(0,Q) k^2$. This proves the uniform amplitude law with
```math
A_\sigma=L^2 M_\sigma(0).
```
At $`Q_*`$ both end phases are $O(1/m)$ by (4). Thus $L=mk+O(m^{-2})$, giving $k=L/m+O(m^{-3})$ and the asserted improved error.

For the width, let $\tau=(-1)^m\sigma$ be the sign of the final half-continent arc. Both coasts reach a zero simultaneously by symmetry (or by taking limits from the interior). At the right endpoint in space let $s=\pm1$ distinguish the two possible zero positions relative to the final turn. Then
```math
L(Q)=mk+s\theta_\tau(c,Q)k+O(m^{-2}),\qquad
k=L(Q)/m-s\theta_\tau(c,Q)L(Q)/m^2+O(m^{-3}).
```
The right crossing flux is
```math
-\tau d(c,Q)\{s k+C_\tau(c,Q) k^2\}+O(m^{-3})
```
with the **same** smooth coefficient $C_\tau$ at either choice of $s$. In fact the signed crossing parameter of the turn-to-zero map is a smooth function of $s k_m$ with derivative one at zero. The coefficient of its square can be evaluated at the coast with $O(k)$ error, and $k_m=k+O(m^{-3})$ by (2). The sign of the physical flux at that zero is $-\tau s$. For clarity the coefficient is
```math
C_\tau=-\tfrac13\partial_z\theta_\tau .
```
To verify this, take $F=F_\tau$ at the last turn. For $l_0=s k_m/(F H^{1/3})$, the signed time expansion there is $l=l_0-F' l_0^2/(6F)+O(l_0^3)$ by the height integral. Substitution in $`H(t+l)^{1/3}\int_0^l F(t+u)\,du`$ gives quadratic coefficient $H^{-1/3}(F'/F^2+H'/(HF))/3$ in $s k_m$. This is the displayed derivative since $\partial_z=H^{2/3}\partial_t$. Thus the forcing at the endpoint satisfies
```math
\Phi(0,Q,c)=-\tau s\,d(c,Q)L(Q)/m+J_\tau(Q)/m^2+O(m^{-3})
```
where $J_\tau(Q)=\tau d(c,Q)(\theta_\tau L(Q)-C_\tau L(Q)^2)$ with the weights and $C_\tau$ evaluated at the coast, independent of $s$. Write $U(Q)=d(c,Q)L(Q)$. Taylor expansion with $`P_*\ne0`$ gives
```math
Q_s=Q_*-\tau s R/(2m)
+\frac{J_\tau(Q_*)+U'(Q_*)R/2-\Phi_{QQ}(0,Q_*,c)R^2/8}{P_* m^2}
+O(m^{-3}).
```
Subtracting proves the sharper length formula. In particular it applies separately on either equatorial branch. In fact $J_+(Q)-J_-(Q)=U(Q)$ since the two weights sum to one. Thus the interval with warm final land is shifted towards higher $Q$ by $R/(2m^2)+O(m^{-3})$ relative to the one with icy final land at both ends of the interval. Their intersection has length $R/m-R/(2m^2)+O(m^{-3})$ and their union has length $R/m+R/(2m^2)+O(m^{-3})$.

For odd $N$ at $`Q_*`$ the leftmost turn has $z_0=-L+O(N^{-2})$, and $k=2L/N+O(N^{-3})$, by the two small end phases. The middle turns have positions $-k/2+O(N^{-2})$ and $k/2+O(N^{-2})$. Their signs are opposite. At $0$, let $\nu$ denote the sign with larger $\theta_\nu(0)$, assuming the two weights differ. The equator is on that arc, since its adjacent zero towards the other turn lies at distance $\theta_\nu(0) k+O(N^{-2})$ from the turn. Formula (3) gives
```math
(N/2)^2 y(0)=\nu A_\nu\left(1-\frac1{4\theta_\nu(0)^2}\right)+O(N^{-1}).
```
Here $\nu=-1$ and the limit is about $-0.141280$. For equal weights the scaled height tends to zero by the same zero location and speed bounds.

There is also a formula throughout an odd branch. Put $j=(N-1)/2$, $\beta=(-1)^j\sigma_L$, $s=\sigma_L\lambda/R$ and $u=(1+s)/2$ (here $u$ denotes a fraction of the middle step). Then
```math
(N/2)^2 y(0)=
\beta A_\beta\left(1-\frac{u^2}{\theta_\beta(0)^2}\right)_+
-\beta A_{-\beta}\left(1-\frac{(1-u)^2}{\theta_{-\beta}(0)^2}\right)_+
+O(N^{-1}),
```
where the constants are evaluated at $`Q_*`$ and $(v)_+=\max(v,0)$. To see this, both endpoint coordinates in (4) equal $s+O(N^{-1})$. By (2) the midpoint of the two central turns agrees with the midpoint of the two extreme turns to $O(N^{-2})$. That midpoint is $-s k/2+O(N^{-2})$ by (3), because $Z_L+Z_R=0$ and the endpoint weights sum to one by symmetry and opposite signs. Thus the middle turns are at $-u k$ and $(1-u)k$ up to $O(N^{-2})$, with $k=2L/N+O(N^{-2})$. Between these turns the signed leading parabolas terminate at their common zero, at fraction $\theta_\beta(0)$ of the step to $O(1/N)$. This gives the positive parts by (3). At a switch or at a turn a position error $O(N^{-2})$ costs only $O(N^{-3})$ in height since $|dy/dz|=O(1/N)$. This covers also $u$ within $O(1/N)$ of either end, including a slight overshoot. The two opposite equatorial signs at the ends of the scaled range are consistent with reflection, which exchanges the middle signs and sends $s$ to $-s$.

### Displaced coasts

Take $b_L=c-e+O(e^2)$, $b_R=c+e+O(e^2)$, smooth with these derivatives at zero. The flux derivative at fixed coast temperature and fixed $Q$ is
```math
\Phi_b(0,Q_*,c)=203-B-0.94 Q_* S(c).
```
Indeed the warm continuation has zero spatial derivative there, so the required adjustment in $r$ has zero first derivative. The equation gives the spatial derivative of the flux. Thus
```math
V=q'(c)=-\Phi_b/P_*=113.6426112\ldots>0 .
```
The a priori inequalities $|Q-q_i|\le C/N$ give $N|e|\le C'$ for small $e$, since $q_R-q_L=2Ve+O(e^2)$. This justifies the bounded scalings used in (4) for all possible matches in this setting.

For each large $N$ and each of its two types, (5) gives a sharp persistence test. With $\xi=Ne$, the two scaled intervals have centers $-V\xi,V\xi$ to $O(N^{-1})$ and half lengths $R+O(N^{-1})$. Each endpoint error is also $O(N^{-1})$ in first derivative in $\xi$, by (4) and the implicit function theorem. Consequently both types persist strictly inside
```math
|N(Q-Q_*)|+V N|e|<R
```
away from its boundary by more than $C/N$, and neither persists outside by more than $C/N$. More exactly, the simultaneous open interval for each type has length
```math
\frac{(2R-2V N|e|)_+}{N}+O(N^{-2})
```
in $Q$ (positive part denoted by the subscript). For $e>0$ near the cutoff the lower endpoint comes from the right ocean and the upper one from the left. Their scaled separation has derivative $-2V+O(N^{-1})$ in $\xi$. It vanishes once, at $e=R/(VN)+O(N^{-2})$ for each type. The opposite displacement follows by reflection. Contact inclusion is as in (5) and the paragraph following it. In particular for each fixed sufficiently small nonzero displacement there is a finite ceiling throughout the fixed neighborhood, and the maximum over $Q$ there satisfies
```math
N_{\max}(e)=\frac{R}{V|e|}+O(1),\qquad R/V\approx0.16032167 .
```
For the lower bound take an integer a sufficiently large fixed amount below the leading expression and $`Q=Q_*`$. The necessary inequality gives the upper bound (first restrict to counts at least half the leading expression). For a rigid shift in latitude by $\alpha$ radians substitute $b_{L,R}=\sin(\pi/8\mp\alpha)$, so the corresponding coefficient is $R/(V\cos(\pi/8))$. This is a local conclusion in forcing and geography.

## Total count, including nonsymmetric profiles

Here we give the argument ruling out an uncountable family at a bounded count. It requires more than the asymptotic expansion. [The ocean proof](ocean.md) establishes these facts for the model.

1. For nearby parameters the regular polar solutions have at most two sea crossings on either side. Any internal crossing is simple. The only possible limiting loss at a pole is a polar value equal to the sea threshold, whose continuation is specified there.
2. At the distinguished parameters there is **no** global solution touching either applicable threshold at a coast or the sea threshold at a pole. This statement concerns actual solutions, excluding land identically at threshold.

First fix a bound $N_0$ on $N$. Solutions with this bound have compact limits as parameters tend to the distinguished ones. For detail, upper and lower constants bounding $(QfS-203)/B$ bound $T$ by the maximum principle, or by integrating the equation against the positive part of $T$ minus the upper constant and similarly at the lower end. Thus $w'=BT+203-QfS$ is uniformly bounded, and the pole conditions give $|w|\le C(1-|x|)$. So $T$ and $w$ are uniformly Lipschitz. Take uniformly converging subsequences and limits of the finitely many join positions and signs. On each surviving open piece the limit solves the same smooth equation, by integration, with the closed sign constraint. Each phase's forcing at its threshold is nonzero except possibly at isolated points, so no such piece is identically at threshold. The polar piece is regular by boundedness and the regular-mode representation. On land energy is bounded below by the bounded count estimate. Hence interior land contacts are simple, and this argument excludes a constant threshold limit. At sea the sign and pole arguments of [ocean.md](ocean.md) apply also to these piecewise limits. This proves that the limit is a solution, allowing contacts at coasts and poles provisionally. By item 2 it has none there. Interior zeros are simple, hence persist individually by uniform convergence of temperatures and derivatives on compact subintervals away from the poles. Off neighborhoods of the zeros there is a strict gap to the relevant thresholds, including at the ends. Thus the counts and signs stabilize.

It follows by contradiction that for each fixed $N_0$ the exceptional contacts are absent throughout a sufficiently small neighborhood of the distinguished parameters among solutions with $N\le N_0$. At any fixed parameters there, the same compactness argument works, since the limiting number of sign changes cannot increase (any finitely many strict sign alternations in the limit occur already along the sequence). For the possible emergence of a boundary contact in a limit, count only interior changes as before.

At such fixed parameters let $K_0$ be the set of left polar temperatures of solutions with $N\le N_0$. This is compact. Each temperature determines at most one such profile, by regular linear propagation and simple crossings. Near each member, shoot to a point strictly inside the last polar segment, then require that the coefficient of the singular mode in the remaining linear equation vanish. All the crossing locations up to that point are real analytic functions of the starting temperature locally by the implicit function theorem. The coefficient is therefore a real analytic scalar function. Its nearby zeros give exactly the shooting set locally. Indeed the strict signs persist away from the simple zeros and on the final regular segment, whose regular coefficient depends continuously on the data. To exclude additional nearby shoots with different itineraries, use compactness and uniqueness at the limiting temperature, with the stabilization just proved.

Consequently each point of $K_0$ is either isolated or interior, by the identity theorem in one variable. An infinite compact subset of the line with this property is impossible. It would have a limit point, hence a nonempty interior, but an endpoint of a component of that interior is a nonisolated member outside the interior. This proves finiteness for bounded counts.

Choose $N_0$ once above the uniform large-count cutoff, then shrink the neighborhood for this single finite-count argument. At the centered critical parameter the infinite tail has two profiles for every large $N$, so the exact cardinality is $\aleph_0$, also if restricted to even profiles. Off the critical parameter, or for nonzero displacement in the neighborhood, the large-count bound gives only finitely many possible counts, each with at most two profiles above $N_0$. This proves the asserted local characterization.


### A consequence for the number of solutions nearby

In fact the bounded-count contribution is uniformly bounded near the distinguished parameters. Cover the finitely many distinguished solutions with $N\le N_0$ by their shooting charts. Each scalar residual at its isolated zero has some finite order $l$. Its $l$-th derivative in the polar temperature stays nonzero on a small product neighborhood in temperature and parameters, since the propagation and simple crossings depend smoothly on the parameters. Rolle's theorem bounds the number of zeros there by $l$. Compactness shows that all solutions with $N\le N_0$ are in these charts for parameters close enough.

Write $`\delta=|Q-Q_*|+V|e|`$ for the displacement normalization above. For $`0<\delta\to0`$ the **total** number of equilibria is
```math
\frac{2R}{\delta}+O(1).
```
Indeed for large counts both types occur for $`N\delta<R-C/N`$ and none occur for $N\delta>R+C/N$. This follows from (4) and (5), using the a priori restriction to bounded $N\delta$ and $`N(q_i-Q_*)=\pm VNe+O(1/N)`$ there. Below half of $R/\delta$ the first inequality holds for all sufficiently large counts, and above half the possible transition has only $O(1)$ integer counts. Each has at most two profiles. For the even subset at $e=0$ the corresponding formula is $`R/|Q-Q_*|+O(1)`$.

## Coast and mean at the critical parameter

This proves the limits and the side of approach stated as [Conjecture 2 on the earlier page](../climate-equilibria-one-insolation/CONJECTURES.md). For an even solution at $`Q_*`$ set $\tau=(-1)^m\sigma$ and $D_\tau=L^2M_\tau(c)>0$. With $r$ the sea edge and $`\bar T=\int_0^1T\,dx`$ the area mean, (3), (4) and the ocean implicit function theorem give
```math
m^2 y(c)=\tau D_\tau+O(1/m),\qquad
m^2(r-r_*)=\tau D_\tau/G_r+O(1/m).
```
For the mean, use the reference $`\bar T_*`$ from land at $-1$ and the limiting ocean. This reference profile itself is excluded. Integrating the ocean equation gives $`\Phi+B\int_c^1 T\,dx=\int_c^1(Q f S-203)\,dx`$. Hence the derivative of the ocean integral in the coast deviation at fixed $`Q_*`$ is
```math
\mathcal O=\frac{(0.94-0.4)Q_*S(r_*)/G_r-\Phi_y}{B}.
```

For the land integral use consecutive pairs of full arcs in $[0,c]$, omitting at most a bounded number of partial or unpaired arcs. Write $k=L/m+O(m^{-3})$ as above. In a pair freeze all coefficients at its first turn. Arc lengths in $z$ are $2\theta_\pm k+O(k^2)$, so the corresponding lengths in $x$ are $2(a/d^2)\theta_\pm k+O(k^2)$. The mean of $y$ on each such arc is $\pm(2/3)M_\pm k^2+O(k^3)$ by (3), since the mean of $1-s^2$ on $[-1,1]$ is $2/3$ and $dx/dz$ varies by $O(k)$ there. All errors are uniform by (2). The paired mean is consequently
```math
\frac{d^2 k^2}{3a}\left(\frac1{b_+}-\frac1{b_-}\right)+O(k^3).
```
Indeed $(1/b_+^2-1/b_-^2)/(1/b_++1/b_-)=1/b_+-1/b_-$. Replacing the frozen coefficient by its value at each $x$ costs $O(k^3)$ in the integrand, and the omitted pieces contribute $O(k^3)$ in total. It follows that
```math
m^2(\bar T-\bar T_*)=
L^2\int_0^c\frac{d^2}{3a}\left(\frac1{b_+}-\frac1{b_-}\right)dx
+\tau\mathcal O D_\tau+O(1/m).
```
The constant lies in $(6.433,6.435)$ for $\tau=+1$ and $(-3.285,-3.283)$ for $\tau=-1$, by [constants.py](constants.py). Both edge and mean are eventually above their reference values for warm final land and below for icy final land.

## Verification boundary and numerical comparison

The exact arithmetic is described in [ocean.md](ocean.md), including the series tails and integration error. Run both checks there. The proof is on paper with finite interval verification. No explicit starting index for the eventual results is inferred from the numerical runs.

[Shooting data](shooting.txt) from [shoot.py](shoot.py) provide a separate floating-point comparison. On each land arc the script uses the Taylor recurrence for the linear equation in $x$ through degree 20, locating the next zero by Newton iteration initialized from its quadratic truncation. At sea it uses the regular polar series and three Taylor steps from the crossing. For the two width endpoints it enforces a zero at the coast as crossing number $m$ or $m+1$ from the equator and matches ocean derivative there. At $`Q_*`$ it enforces derivative matching at the actual coast height. The odd-count comparison shoots across the entire land. The final test takes an angular displacement, shoots from a threshold coast to the other threshold coast, and solves the length and derivative equations. It labels the number of crossings **including both coast contacts** as $N+2$. For the negative angular shift used there the first interior segment is warm, the last icy. Both phases reach endpoints ($s_L=-1,s_R=1$), as predicted for the limiting intersection of the two intervals. The numerical tests use neither stability nor a smoothed albedo. The correctness of these floating-point tests is unnecessary for the certificates.


An optional check in [samples.py](samples.py), justified at the end of [ocean.md](ocean.md), uses the floating-point output only as initial guesses. It independently certifies these values rounded to eight decimal places.

| $m$ | equator | $m^2\lvert T(0)+1\rvert$ at $`Q_*`$ | $m$ times separation of the two coast contacts |
|---|---|---:|---:|
| 40 | warm | 2.19985435 | 18.21690336 |
| 40 | icy | 2.34240673 | 18.22055079 |
| 41 | warm | 2.19861606 | 18.22049397 |
| 41 | icy | 2.34354487 | 18.21702273 |

### Robustness of the hypotheses

In particular one can vary the positive constants $B,D$, the outgoing intercept, the two coefficients of the even quadratic sunlight, the three fractions, the two thresholds and the centered half-width in an open neighborhood of the stated values. To see this, first continue the limiting ocean by the two implicit equations at the coast. The nonzero $G_r$ and $`P_*`$ give an invertible derivative in $r,Q$, and the warm and icy pieces keep their signs. The land strict inequalities, sea sign change with nonzero slope and sea inequalities at the pole and $0.87$ persist. The homogeneous modes and their derivatives depend smoothly on the constants on compact subsets away from their singular ends by the power series or the linear equation. At the pole the regular series is uniform there for nearby coefficients, and $R(x)$ in [ocean.md](ocean.md) still grows at most logarithmically, uniformly. All strict tests in the ocean exclusion proof persist on their compact pieces (using the same inequalities on the exact functions). In the tail one still has $\kappa(1)=0$ and the same strict derivative bound. In the initial region the identity $Y(c)=-10$ at $r=c$ follows with the new sea threshold in place of $-10$. The unique root in the increasing interval is the continued limiting root. The opposite-coast exclusions have strict margins and the extra ice-to-warm land crossing there is simple. Equivalently one may pass to a limit in any contrary sequence of exceptional matches away from the limiting sheet. On the sheet at the continued critical parameter the only land contact has zero flux, impossible for an actual land arc. This gives the same conclusions, with the constants evaluated at the new coefficients. The specific numerical enclosures are for the published values only.

