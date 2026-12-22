# Second derivations and scope of the Lean proofs

These are second derivations and reproductions by the AI session that
wrote the proofs. They are not independent reviews. The separate
[referee report](audit-opus/AUDIT.md) did not check §4 in detail. The two symbolic
timing checks use different algorithms. No simulation or grid experiment
is used to extrapolate to general parameters.

## 1. Order proof

[Order.lean](lean/Order.lean) uses Lean 4.33.1 with Mathlib. The parameters
are real, the two sections $`f,g`$ are the bad and good sections of
the value, and $`M`$ is binary expectation. Here is the correspondence
to [proof.md](proof.md).

* `chord_subinterval` proves the extension of the lowered chord to
  every subinterval for a convex section, and `wait_chord` applies
  it to a discounted affine prediction and mixture with arbitrary
  additive reward.
* `wait_endpoint` proves (W) given (K), the two component span bounds,
  the endpoint monotonicity inequalities and the known one-step
  reward difference. The symbols $`u,s`$ denote the two transition
  probabilities from bad and good.
* `closure` recovers the lowered chord for bad and (E) for good
  from (K), the paid-probe lower bound and the good chord.
  `exchange` proves (I) by convexity and (E).
* `endpoint_max` and `best_destination` give a second argument for
  the crucial induction in §3. Index rows by the remaining list
  $`S`$, and suppose a positive maximum of
  $`f_S(1)-g_S(0)+c`$ exists. It is attained by compactness and
  continuity. Direct probing gives a lower bound of zero. A strictly
  positive excess requires a competing probe $`q>0`$ by (W)
  and exclusion of known bad probes. Replace that probe by zero
  to form row $`T`$. Then $`g_S(0)=g_T(q)`$ by symmetry and
  $`f_S(1)\le M_q(f_T(1),g_T(1))-c`$. These are exactly `alt`.
  By the good chord the excess is at most $`1-q`$ times the excess
  in row $`T`$, contradicting maximality. Thus (K) follows, and
  so does (I). Lean proves these implications for an arbitrary
  indexing type. The paper uses induction instead of a maximum.

Lean does not construct the list recursion, prove its regularity, or
formalize the stochastic process, the limits, the timing exclusion,
or the large-population and unequal-rate results. The verification
script requires all seven theorems to report only the standard axioms.

[check_grid.py](checks/check_grid.py) computes a restricted value by taking
only the largest belief and never leaving good. It then checks the
one-step waiting and intervention comparison by construction and
exhaustive single probes, respectively. At each of 33,480 comparisons
the arithmetic is exact. The grid includes hidden beliefs on both
sides of equilibrium. The computed relative value omits the state
independent one-step contribution. It checks even the free-change
inequality from good, the endpoint relation, separate convexity,
the chord condition and slope bounds. This checks the finite recursion
with its terminal bonus alone.

## 2. Continuous time

One separate way to verify the passage to optimality uses the first
natural jump. For a fixed selected state $`i\in\{0,1\}`$ let
$`q_i=1,d`$ respectively. Along a flow before reacting to a natural
jump, (7) is the integrating-factor inequality
```math
H_i(P)\ge e^{-(q_i+\lambda)t}H_i(F_tP)+
\int_0^t e^{-(q_i+\lambda)s}
[i-g+q_i H_{1-i}(F_sP)]ds .
```
It follows also by iteration of (6) with the coefficient of $`H_i`$
moved to the left and summing a geometric Riemann sum. Stop at a
planned timeout or a natural jump, whichever occurs first. Conditional
on the record and the whole private seed, the no-jump path specifies
the timeout, and the jump time has the exponential density in this
formula. This proves the waiting verification by conditioning directly.
The timeout can include the horizon. Reapply at each natural jump or
change and telescope. Integrable counts justify the limit of truncated
sums. A first-contact rule realizes equality by the strict-continuation
identity up to the timeout and continuity at its endpoint. For unequal
rates replace $`q_i`$ by the rate from the selected state on the
current label. This argument avoids the compensated-martingale
calculation in §5. Independently, (9a) sandwiches the grid scalar and
the all-policy optimum by rounding at the ends of visits. The estimate
continues to apply to instantaneous visits of duration zero.

## 3. Strict comparison with constant timers

A separate support check uses the invariant duration law in
[timing.md](timing.md) §5. Its two-step common component has a
positive density for both durations above $`s`$. From such a pair
the next duration has positive density everywhere above the minimum,
which is zero for cool-off and $`s`$ for call-gapping. This gives
the whole required support of the previous length. The expected
integrated waiting slack and intervention slack are nonnegative.
If a compact piece has strictly positive slack it occurs with
positive probability under this law and the time per visit has finite
mean. Equivalently, sum conditional expected slacks along the visits
using the mixing argument for (24), truncating to that compact piece.
The same lower bound holds as a time average by the visit rate. Thus
optimality forces (11). For call-gapping the coefficient test can
also be written $`(1+a+ar^3)(J(s)-D(s))-J(s)`$. It is negative
because $`J(s)\ge0`$ and the integral with the affine expression for
$`D`$ implies $`(1-ba r^3/[(1+b)(2+b)])(D(s)-J(s))=D(s)/(1+b)`$.

For cool-off the curvature identity has a useful alternative check.
The derivative of bad value minus switch value on a waiting ray
is $`a(h_0-S)-R`$. Along a boundary ray the first derivative of the
difference vanishes at contact. The tangential derivative of $`R`$
on the face $`u=s`$ is zero. Thus at the endpoint $`(s,0)`$ the
incoming second-order coefficient for the gap is minus one half the
older derivative of $`R`$. The good-value integral smooths this
coefficient away to third order. Propagating the two sections into
the switch obstacle at $`(s,s)`$ multiplies the coefficient by
$`1-Q`$, the probability of arriving bad. Its derivative in the
younger coordinate cancels the linear term of the extended drift
there. This gives
$`(1-Q)R_u(s,0)=R_v^+(s,s)`$. The integral calculation in §4 of
the timing proof uses only one-sided expansions and does not assume
twice differentiable value functions.

[check_timing.py](checks/check_timing.py) expands the reduced linear rows
in the two parameters. [audit_timing.py](checks/audit_timing.py) instead
starts from the derivatives and moments. It uses rational values of
the positive odds $`b/(1-b),r/(1-r)`$. It obtains the younger
derivative by integrating the affine continuation. It determines
$`Y`$ by differentiating the bad formula (16) at zero, adding
$`Q D'(0)`$ and using (12). It solves the corner good equation in
$`X`$ after using (12) at the corner. Its residual slope is
$`E/[b(1+b)]`$. The first row uses the two raw derivatives of the
drift. The second integrates the Lipschitz lower bound for $`J(0)`$.
In this linear calculation occurrences of $`a`$ as a bias constant
are homogenized to $`D_0-rX`$, including the factor in the Lipschitz
bound. The denominators are cleared by the residual slope times
$`b(1+b)^2(2+b)=bt(1+b)`$, with another factor $`t`$ on the
second row. The algorithm never imports the first check.

After clearing these denominators, loose degree bounds are $`(5,8)`$
and $`(6,7)`$ for the rows and $`(11,15)`$ for the determinant.
For instance $`tW`$ has degrees at most $`(2,1)`$, $`E`$ has
$`(1,3)`$, and $`Etx`$ has at most $`(3,5)`$ by (20).
Insert in (22)–(23) to get the bounds by addition of degrees on
products. Multiplication by the corresponding powers of one plus the
odds therefore gives polynomials. Exact tensor Lagrange interpolation
recovers all coefficients from a rectangular array of integer odds.
They are nonnegative, with respective sums 38672, 165840 and
2902504320. These agree with lifting the first arrays by the spare
powers of one plus the odds. Extra off-grid evaluations check the
reconstruction.

## 4. An alternative moment comparison for the rate

Use [rate.md](rate.md) notation. To check the upper estimate, couple
the actual initial spell, ideal spell and a third spell with success
probability $`q`$ by the same uniform test and the same exponential.
Write $`V_i`$ for the transform of the third spell. These are iid
with moments $`R_j`$. Both the actual full-duration transform and
the ideal transform are at most $`V_i`$. The actual transform can
exceed its ideal counterpart only on a missed ideal success. In a
window the product excess is thus bounded above by the sum over
positions of the missed-success indicator times the product of all
other $`V_i`$ in the window. For position $`l`$ starting at zero,
condition out the future independent third spells and use conditional
miss probability $`aP_i`$, bounded by $`a`$ times the product of the
previous $`m`$ third transforms. This gives
$`aR_2^l R_1^{2m-1-2l}`$ per start in the sum, with the same bounded
index shifts as in §2 there. Since $`R_1^2\le R_2<r`$, the sum of
these errors is $`O(m R_2^{m-1})`$. The bad-time bound (26)
also follows by replacing all durations by these third spells.

For the opposite direction the window shortfall from the ideal
product $`U`$ is bounded by $`U\min(1,\sum C_i/a)`$.
Cauchy–Schwarz over windows and probability, (29) and the second
moment of $`U`$ bound the normalized expected shortfall by
```math
\sqrt{(r_2^m\nu_T+o_T(1))\,
((m/a)(1+1/d)w_T+o_T(1))}.
```
By (28) this is asymptotically $`O(\sqrt m (r_2 r)^{m/2})`$
after taking the time limit. This again gives the same leading
constant by (25). The exact grid script additionally checks the
ideal moments by enumerating binary words up to length eight.

## 5. Different speeds

For the cutoff, a separate accounting uses a label-dependent
additive constant $`t_i=-a k_i/2`$ in the bonus of
[unequal.md](unequal.md). Each single conditional increase is
then at most $`a(k_i+k_j)/2\le c_*`$. For necessity under the
alternating long-gap rule this same adjusted increment tends uniformly
to $`c_*`$ after initialization. In the example, every three
destinations either include the fast label or have a zero-probability
slow entry. With the unadjusted bonus their total conditional gains
are bounded by $`21/40`$, while the three fees total $`24/40`$.
The two slow channels alone give the strict reverse comparison with
staying also by the [earlier two-channel result](../channel-switching-optimal-policies/README.md).
