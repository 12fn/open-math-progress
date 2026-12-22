# Ice bands at fixed insolation in the Samuelsberg–Jakobsen model

## Results and solution concept

Use the dimensional equation of [Samuelsberg and Jakobsen (2023), §§1.1, 2.3 and Appendix A](https://arxiv.org/pdf/2312.09032), with exactly [Table 1 and (34) of the journal article](https://npg.copernicus.org/articles/32/23/2025/npg-32-23-2025.pdf#page=5) and $\varepsilon=0$. Use step albedo for equilibria. All decimals specifying model constants and test bounds are exact. Temperatures are in °C and $Q$ in W m$`^{-2}`$.

**Theorem 1.** At $Q=297$ there are at least 48 distinct reflection-symmetric equilibria. Their area-weighted global mean temperatures differ pairwise by more than 0.0005 °C. With $n$ denoting the number of critical latitudes per hemisphere (excluding coasts), we obtain one for each of the following pairs of equatorial state and $n$.

| Equatorial state | $n$ |
|---|---|
| Icy | $0,1,\ldots,23$ |
| Warm | $0,2,3,\ldots,24$ |

The list is not claimed to be complete. Numerically there is a further state with two sea crossings per hemisphere, outside these types.

For $n>0$ there is one sea crossing and $n-1$ land crossings per hemisphere. Both $n=0$ profiles have the same ice status everywhere, respectively frozen and ice-free.

**Theorem 2.** There exists a fixed $`Q_*\in(297.38,297.41)`$ with the following property. For each sufficiently large integer $m$ there are at least two symmetric equilibria at $`Q_*`$ with $m$ land crossings and one sea crossing per hemisphere, one of each equatorial state. In fact there are constants $b>0$, $m_0$ such that the same conclusion holds for each $m\ge m_0$ at every $Q$ with $`|Q-Q_*|\le b/m`$. The equatorial distances from land freezing of the constructed solutions are bounded above and below by positive constants times $m^{-2}$.

The order of the guaranteed forcing width is sharp locally. For solutions from the same land shooting and ocean construction, with sufficiently small positive equatorial distance and $(r,Q)$ sufficiently close to $`(r_*,Q_*)`$ defined below, $m$ large forces $`|Q-Q_*|\le C/m`$ for a fixed $C$.

Thus a single forcing admits infinitely many configurations, each with finitely many crossings. This does not assert infinitely many at 297. Infinite multiplicity by shooting has a precedent in a simpler climate model [Díaz and Tello (2002)](https://doi.org/10.1002/mma.289). Here the ocean supplies a boundary condition for the land, and we must show it passes through specific coast data at the stated parameters.

Let $x=\cos\theta$, where $\theta$ is colatitude. By even reflection work on $[0,1]$. Land ends at
$c=\sin(\pi/8)=\sqrt{2-\sqrt2}/2$.
Write $p(x)=1-x^2$, $s(x)=1.239-0.716x^2$,
$B=2.09$, $D=0.208B$ and
```math
LT=-D(pT')'+BT=Q f s-203.
```
Indeed $`\sin\theta\,T_\theta=-pT'`$ and the insolation factor is $0.523+0.716\sin^2\theta$. The heat capacities multiply zero. The absorbed fraction $f=1-a$ is $0.4$ under ice, $0.7$ on warm land and $0.94$ on warm sea. Define warm by $T>h$, icy by $`T<h`$, with $h=-1$ on land and $h=-10$ at sea.

We construct $C^1$ profiles, analytic in each open zone with regular one-sided extensions to its ends, solving the equation there with $T'(0)=0$ and finite $T'(1)$. They match temperature and flux at every join and satisfy the polar zero-flux conditions after reflection. This is also the weak equation by piecewise integration. No value of the discontinuous forcing at an isolated interface affects it. Both thresholds are checked on their respective sides of the coast. A change of status there need not be a critical latitude, as in §2.3 of the preprint. All actual threshold contacts in these solutions are crossings.

### Signs on continuous intervals

Throughout $297\le Q\le298$, the right side for $L(T-h)$ is
$g_f=Q f s-203-Bh$. It is strictly negative under the ice prescription everywhere, positive on warm land, and positive on warm sea for $x\le0.87$. These follow by monotonicity from the three endpoint tests in `check_forcing`.

If the two endpoints have the prescribed weak sign and $g_f$ has the same strict sign in the open interval, the prescribed sign is strict inside. For example, at a nonpositive interior minimum of $T-h$, the operator gives a nonpositive result. Reverse signs for ice. A polar endpoint in the ice case does not even require an endpoint check if the other end is nonpositive. A nonnegative maximum at 1 would have $T'(1)\ge0$ and give $2DT'(1)+B(T(1)-h)\ge0$, impossible by the limiting equation. At an interior ice edge with zero slope, the one-sided second derivative on the icy side would be $-g_{0.4}/(Dp)>0$, contradicting the icy sign there. This proves transversality wherever these signs hold.

## Basis and arithmetic used in both certificates

Write $P=P_Q=a+b x^2$ where
```math
b=-0.716Q/(B+6D),\qquad a=(1.239Q+2Db)/B .
```
Then $LP=Qs$. For $\beta=B/D$, take $LE=LH=0$ with
```math
E(x)=\sum_{j\ge0}e_j x^{2j},\qquad H(x)=\sum_{j\ge0}h_j((1-x)/2)^j,
\qquad e_0=h_0=1,
```
```math
\frac{e_{j+1}}{e_j}=\frac{2j(2j+1)+\beta}{(2j+1)(2j+2)},\qquad
\frac{h_{j+1}}{h_j}=\frac{j(j+1)+\beta}{(j+1)^2}.
```
Substitution gives these recurrences, using $(t(1-t)H_t)_t=\beta H$ for $t=(1-x)/2$. Each ratio tends to one, so the series and termwise derivatives converge inside the unit disk of their argument. $E'(0)=0$, $H(1)=1$, and
```math
p(E'H-EH')=K=-H'(0)>0
```
by differentiation and positivity of the coefficients. Use $E$ only away from the pole.

The module `bounds.py` uses closed intervals with integer endpoints in units of $1/S$, $S=10^{32}$. It forms exact sums and differences, takes min and max of the four endpoint products and rounds out, and multiplies by an outward reciprocal for division (excluding zero). Python integer floor division and negation give floor and ceiling. The square root bounds follow from integer square root on the rescaled endpoints. Input rational strings are parsed as fractions.

For either series the coefficients of indices 0 through 359 are bounded by 100 by direct interval recurrence and the subsequent ratios are at most one (already so from $j=4$). For $0\le t\le z=77/100$ the omitted part of either series and of its first argument derivative lies between 0 and
```math
100 z^{N-1}\left(\frac N{1-z}+\frac z{(1-z)^2}\right)<1/S,\qquad N=360.
```
This sums $100 j z^{j-1}$ from $N$ on. The inequality is checked as a rational comparison. Horner's rule updates a partial polynomial $w$ and its derivative by $(a_j+tw,w+tw')$, using nonnegativity to multiply endpoints in order. One grid unit is added to each upper bound before the chain rule. The checker verifies the argument range on every call. The only unbounded series work in either proof is justified by these estimates.

## Proof of Theorem 1

For a prescribed ordered set of joins $z_i$ (coast included) let $f_i$ be the fraction immediately to the left of join $i$ and $\Delta_i=f_i-f_{i+1}$. Indices start at zero. For a unit cutoff of the forcing $Qs$ on $[0,r]$ take
```math
U(x;r)=
\begin{cases}
P(x)+u(r)E(x), &x\le r,\\
v(r)H(x), &x\ge r,
\end{cases}
\quad
u=\frac pK(PH'-P'H),\quad v=\frac pK(PE'-P'E)
```
where the coefficients are evaluated at $r$. The Wronskian proves matching of values and first derivatives. The boundary conditions follow at once. Superposition gives
```math
T=-203/B+f_{\rm last} P+\sum_i \Delta_i U(x;z_i)
```
where $f_{\rm last}$ denotes the polar fraction. In zone $j$ (after $j$ joins), the $P$ coefficient telescopes to $f_j$, the $E$ coefficient is $\sum_{i\ge j}\Delta_i u(z_i)$ and the $H$ coefficient is $`\sum_{i<j}\Delta_i v(z_i)`$. This explains the formulas in `system`.

Omit the coast from the unknowns and impose $F_i=T(z_i)-h_i=0$ at all other joins. Differentiating the Wronskian expressions using the equations gives $u'=QsH/(DK)$ and $v'=QsE/(DK)$. The two formulas for the partial derivative of $U$ in $r$ agree at $x=r$. Thus in the ordered region
```math
J_{ij}=\mathbf{1}_{i=j}T'(z_i)
+\frac{\Delta_j Qs(z_j)}{DK}
E(\min(z_i,z_j))H(\max(z_i,z_j)).
```
In particular this includes both the moving evaluation point and the moving forcing jump.

Each line of `profiles.txt` begins with an equatorial temperature label and gives the center $d$ of the $n$ unknowns in increasing order. The checker takes the equatorial state from the label, alternates at the $n-1$ land crossings when $n>0$, and uses the following sea prescriptions in increasing $x$.

* For $n=0$, retain the equatorial state.
* For $n=1$, use icy then warm.
* For $n\ge2$, use warm then icy.

The checker inserts $c$ and checks strict ordering inside $(0,0.87)$ on the entire closed box $X$ of radius $\rho=10^{-10}$ in the maximum norm around $d$. In `check_297.py`, `test` uses an integer-grid approximate inverse $A$ of the interval Jacobian midpoint. Its construction needs no assumption of accuracy. For each row the checker proves
```math
|(AF(d))_i|+\rho\sum_j\sup_{X}|(I-AJ)_{ij}|<\rho
```
by interval upper bounds. The code multiplies through by $S^2$, with $R=S\rho$. Thus $x\mapsto x-AF(x)$ maps $X$ into itself by the integral mean value formula, and is a strict contraction there. Also $AJ(d)$ is invertible by the norm bound, so $A$ is invertible. The fixed point is a zero of $F$. In dimension zero the explicit solution needs no test.

The remaining checks over each box give strict endpoint signs at the equator, on both sides of the coast and at the pole. They enclose the equatorial temperatures within $10^{-6}$ of the labels and in strictly ordered disjoint intervals. On any terminal warm sea segment the checker proves that the coefficient of $H$ is negative. There $`T''<0`$ since $`P''<0`$, $H''>0$ and there is no $E$ term. Concavity therefore gives strict warmth in the interior. Every other segment is covered by the sign argument above. This proves the full continuous sign conditions without sampling. The final set comparison requires exactly the types in Theorem 1, with no duplicates. Different types give different ice configurations, and reflection doubles each crossing count.

For these symmetric solutions the area-weighted global mean is $`\int_0^1 T(x)\,dx`$. Integrating the equation cancels the diffusion term by the boundary and matching conditions. Hence with $S_0(x)=1.239x-0.716x^3/3$ the mean equals
```math
\frac{297\sum_j f_j(S_0(b_j)-S_0(a_j))-203}{B},
```
where $[a_j,b_j]$ are the successive zones. The checker evaluates this expression over the boxes, verifies the printed mean labels to within $10^{-5}$ and checks that consecutive sorted mean intervals have gaps exceeding $1/2000$. This proves Theorem 1 subject to the reported finite checks.

## Proof of Theorem 2

### A family of oceans

Take an ocean crossing $r$ near $0.6116325$. On its polar side use
```math
Y(x)=-203/B+0.4P(x)+
\frac{-10+203/B-0.4P(r)}{H(r)}H(x).
```
This is regular, has $Y(r)=-10$, and is strictly icy beyond $r$ by the polar sign argument. Let $v=Y'(r)$. To the left solve the warm sea equation for $W$ with data $(-10,v)$ at $r$. Put
```math
G(r,Q)=W(c)+1,\qquad J_c(r,Q)=W'(c).
```
These are smooth and affine in $Q$ for fixed $r$. Whenever $G$ is near zero the coast is above sea freezing. The earlier warm sign argument applies on $(c,r)$ since $`r<0.87`$. Thus this is an actual ocean, independently of land matching.

For clarity, homogeneous data $(y,w)$ at $r$ propagate to $c$ by taking the linear combination of $E,H$ with coefficients
```math
\frac{p(r)}K\big(wH(r)-yH'(r),\ yE'(r)-wE(r)\big)
```
and evaluating it and its derivative at $c$. The checker subtracts the warm particular solution before transporting and adds it back at $c$. For the derivative at fixed $Q$, the homogeneous function $W_r$ (partial in the shooting location) has data
```math
\left(-v,\ \frac{(0.94-0.4)Qs(r)}{Dp(r)}
-v\frac{H'(r)}{H(r)}\right).
```
Indeed $Y_r(x)=-v H(x)/H(r)$ from differentiation of the threshold condition. Differentiating the moving value and derivative data of $W$ gives $-v$ and $Y''(r)-W''(r)-vH'(r)/H(r)$. The equations with equal Cauchy data give the stated second-derivative difference.

The following inequalities are the certificate in `check_limit.py`. Let $[r_0,r_1]=[0.611632,0.611633]$ as in `limit.json`, $q_0=297.38$ and $q_1=297.41$. Over the entire interval of $r$ we have
```math
G(r,q_0)>0>G(r,q_1),\qquad G_r(r,Q)>0\quad(q_0\le Q\le q_1).
```
Consequently there is a continuous choice
```math
q(r)=q_0+(q_1-q_0)\frac{G(r,q_0)}{G(r,q_0)-G(r,q_1)}
```
giving $G=0$. At the two endpoints the checker gives
$`J_c(r_0,q(r_0))<0<J_c(r_1,q(r_1))`$.
The checker also proves $(J_c)_r>0$ throughout the rectangle by the second transported component, and $(J_c)_Q>0$ by differencing at 298 and 297 (affine dependence). As $`G_Q<0`$, the derivative $q'=-G_r/G_Q$ is positive. Hence $J_c(r,q(r))$ is strictly increasing.
The intermediate value theorem supplies $`r_*`$ unique in this bracket where $J_c=0$, with $`Q_*=q(r_*)`$.

By $G_r>0$ and the implicit function theorem, solve $G(r,Q)=y$ smoothly for $r=r(y,Q)$ near $`(0,Q_*)`$. Shrink the neighborhood to retain $`c<r<0.87`$ and $y>-9$. The ocean then requires the land flux variable at the coast to equal
```math
\Phi(y,Q)=Dp(c)J_c(r(y,Q),Q),\qquad
\Phi(0,Q_*)=0,\quad |\Phi(0,Q)|\le L_0|Q-Q_*|
```
for some finite $L_0>0$. Here $y$ is the deviation of coast temperature from $-1$. The data $y=0$ serve only to locate a limiting ocean. We will match at $y\ne0$.

### Small oscillations on land

Work uniformly for $Q$ in a closed neighborhood of $`Q_*`$ within $(297,298)$ small enough for the preceding construction. On land put $y=T+1$, $a=Dp$, $w=a y'$. With subscript $+$ for $y>0$ and $-$ for $`y<0`$, set
```math
g_+=0.7Qs-203+B,\qquad g_-=0.4Qs-203+B .
```
These have opposite strict signs, respectively positive and negative, bounded away from zero uniformly on $[0,c]$. The equations are
```math
y'=w/a,\qquad w'=By-g_\pm(x).
```
Shoot from $y(0)=\sigma\delta$, $w(0)=0$ for either $\sigma=\pm1$, $\delta>0$. Solve on each side until a zero of $y$, continuing with unchanged data on the other side.

In what follows $U\asymp V$ means two-sided bounds by positive constants independent of $x,Q,\sigma$ and small $\delta$. In a fixed sufficiently small strip $|y|\le\eta$, the energy
```math
\mathcal E=\frac{w^2}{2a}+g_\pm y-\frac B2 y^2
\asymp w^2+|y|
```
is continuous across $y=0$. On each smooth piece
```math
\mathcal E'=-\frac{a'}{2a^2}w^2+g_\pm' y,\qquad
|\mathcal E'|\le C\mathcal E .
```
Here $a$ is uniformly positive with bounded derivative, and the $g_\pm$ and their derivatives are bounded. Integration on any finite concatenation gives
$e^{-Cc}\mathcal E(0)\le\mathcal E(x)\le e^{Cc}\mathcal E(0)$.
Since $\mathcal E(0)\asymp\delta$, choosing $\delta$ small excludes a first exit from the strip. Every zero has $|w|\ge k\sqrt\delta$ for some fixed $k>0$. Thus all zeros are transversal. Successive zeros have opposite flux signs, and bounded $w'$ forces a positive separation for each fixed $\delta$. This precludes accumulation. Boundedness and ordinary smooth linear continuation in each phase now give the solution up to $c$ with
```math
w^2+|y|\asymp\delta.
```
For each positive small $\delta$ the trajectory depends continuously on $\delta$ in the uniform norm. Indeed each of the finitely many crossing times varies continuously by the implicit function theorem on the incoming smooth solution, then the outgoing initial data vary continuously as well. Away from small neighborhoods of the zeros, compact subintervals retain their strict signs. For a crossing exactly at $c$, extend the land equations slightly past $c$ to make the same argument and restrict back. No dependence at $\delta=0$ is required.

Take the continuous increment $\alpha(x)$ of the argument of
$`(y,-\sqrt\delta\,w)`$ from its initial direction, with $\alpha(0)=0$. The vector avoids zero. This lift is continuous also in the parameter $\delta>0$ locally, by uniform continuity of the trajectories near any fixed one and local angle charts along it. On smooth pieces,
```math
\alpha'=\sqrt\delta\,
\frac{y(g_\pm-By)+w^2/a}{y^2+\delta w^2}
\asymp\delta^{-1/2}.
```
In fact the numerator inside the fraction is comparable to $|y|+w^2$ by shrinking the strip, and the denominator is comparable to $\delta^2$ since either $|y|$ or $w^2$ is at least a fixed multiple of $\delta$. Thus the angle increases strictly with $x$ and
```math
A_1/\sqrt\delta\le \alpha(c)\le A_2/\sqrt\delta
```
for uniform $`0<A_1<A_2`$. The successive zeros of $y$ occur at increments $\pi/2,3\pi/2,\ldots$ for either initial direction.

### Closing the match

Fix either initial sign. For sufficiently large $m$ put
$u=(m-1/2)\pi$, $v_0=(m+1/2)\pi$.
Vary $\delta$ downwards from a fixed small value (chosen so the coast always lies in the domain of $\Phi$). The initial coast angle is below $u$ uniformly for large $m$, and it eventually exceeds $v_0$. Stop at the first attainment of $v_0$ and take the last attainment of $u$ before that stop. These exist by continuity on a compact parameter interval ending at any sufficiently small positive value with angle above $v_0$. Between the selected parameters the angle is strictly between the two levels. No monotonicity in $\delta$ has been assumed. On this closed parameter segment
```math
(A_1/v_0)^2\le\delta\le(A_2/u)^2 .
```
At its two ends $y(c)=0$ with opposite signs of $w(c)$ and magnitudes at least $kA_1/v_0$. Choose $b>0$ so small that $`L_0 b/m<kA_1/v_0`$ for all $m\ge1$ and increase $m_0$ so $`|Q-Q_*|\le b/m`$ stays in the allowed neighborhood for $m\ge m_0$. Then
$w(c)-\Phi(y(c),Q)$ has opposite signs at those two ends. Its interior zero matches both temperature and derivative to the ocean. There $y(c)\ne0$, and exactly $m$ land zeros occur strictly before the coast. All have the prescribed switches. The ocean has exactly one crossing. Reflection gives the desired solution, with the displayed bounds on $\delta$. The two choices of initial sign give distinct configurations, as do different $m$.

Finally $`\partial_Q r(0,Q_*)=-G_Q/G_r>0`$ and hence
```math
\Phi_Q(0,Q_*)=Dp(c)\left((J_c)_Q-(J_c)_r G_Q/G_r\right)>0.
```
In a smaller neighborhood this gives $`|\Phi(0,Q)|\ge d|Q-Q_*|`$ for some $d>0$. For any match there from sufficiently small $\delta$, smoothness and the energy bounds give
```math
d|Q-Q_*|\le |w(c)|+C_1|y(c)|\le C_2\sqrt\delta.
```
With $m$ interior land crossings the angle is at least $(m-1/2)\pi$, so $\sqrt\delta\le A_2/((m-1/2)\pi)$. This proves the local converse and completes Theorem 2.

If the albedo were allowed to take intermediate values at the threshold, land held at −1 joined to the limiting ocean would itself be an equilibrium at $`Q_*`$. We use the single-valued step law off the threshold and do not count it.

## Verification boundary

Run `python3 -B check_297.py` and `python3 -B check_limit.py` with their accompanying certificates and shared interval module. Run `python3 -B mutate.py` to repeat both and check rejection of corruptions. Only these finite inequalities and set comparisons are computational inputs. The checker takes the Jacobian formula from the derivation above. The contraction test cannot detect an error in that formula, because the approximate inverse is formed from the same matrix. The separate program `jacobian_check.py` compares the formula with differences of the system for all 9,223 entries. The argument above supplies the analytic passage from finite comparisons to genuine solutions and arbitrarily large crossing counts. Neither the search mesh nor any floating-point root finder enters the proof.
