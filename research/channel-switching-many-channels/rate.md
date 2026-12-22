# Sharp approach to the infinite-supply value

*Written by an AI agent and read by two AI referees from one other vendor. No human has reviewed it. The parameters are fixed and $`n\to\infty`$. The formula is not an estimate for small $`n`$, see [README.md](README.md#theorem-4-how-fast-more-channels-help).*

**Theorem 4.** For fixed $`0<a<1,\ b=1-a,\ 0<c<a^2`$, put
$`m=n-1,\ r=2b/(1+b)`$, and let $`g_n`$ be the optimal average.
Then
```math
G(c)-g_n \sim \frac{bc}{a^2}\, r^{n-1},
\qquad G(c)=1-bc/a^2 .
```
In fact the remainder after the leading term is $`O(\xi^{n-1})`$
for some $`\xi<r`$ depending on the fixed parameters. The proof
gives both bounds. At the cutoff $`c=a^2`$ both sides equal $`a`$ and
the difference is zero. Above it staying is optimal and $`g_n=a`$ for
every $`n`$, and the formula for $`G(c)`$ no longer applies. At zero fee
the difference is $`b^n`$ by the best-channel bound and scans
on increasingly fine grids (at each grid time scan until good or
all channels have been checked, with missed occupation bounded by
the grid width times the expected total natural jump count).

## 1. Loss accounting

By [Theorem 1](proof.md) we need a lower bound on loss only for an
optimal cyclic rule leaving bad. We give an upper bound by a particular
cool-off rule. Use initial hidden beliefs $`a`$. Start indexing visits
by the first paid entry and use real time. Let $`W_i`$ be duration of
visit $`i`$, and set
```math
Z_i=e^{-W_i/a},\quad P_i=\prod_{j=i-m}^{i-1}Z_j .
```
For $`i>m`$, the probability of success just before revealing the
destination is $`a(1-P_i)`$. Indeed the channel was dropped bad
exactly $`m`$ visits earlier in the sense that these visits fill
its entire absence. The first $`m`$ entries have success probability
$`a`$, so take $`P_i=0`$ for them. Let $`N=N_T`$ count paid entries
by time $`T`$, and $`B_T`$ denote time spent bad. Put
```math
\nu_T=\mathbb E N/T,\quad z_T=\mathbb E\sum_{i=1}^N P_i/T,
\quad w_T=\mathbb E B_T/T,\quad \nu_*=b/a^2,\quad k=1-c/a^2.
```
As in the [extension of the earlier page](../channel-switching-optimal-policies/audit-opus/EXTENSION.md), the bonus
$`(c/a)x`$ gives
```math
G-\mathbb E R_T/T=k w_T+c z_T+O(1/T),
\qquad \nu_T=\nu_*+z_T-w_T/a^2+O(1/T).\qquad\text{(25)}
```
The second identity follows also by subtracting the definition of
reward. There is no hidden positive-excess term since all beliefs
are at most $`a`$. Every switch counts.

The policies here have deterministic local count bounds by their
positive minimum reentry ages. Each also has uniformly bounded
expected residual time to the next change for each fixed $`n`$.
For the optimal one use the contact neighborhood from §5 of the
order proof, since $`g_n>a`$. Thus we may continue the visits past
$`T`$. For each fixed $`n`$ any sum of terms in $`[0,1]`$ up to
$`N`$ changes by at most $`j`$ upon shifting the index interval by
$`j`$. In particular a window of future variables may be summed by
its **start**, conditioning on its start by time $`T`$, even when
the intended sum is by its end. The error for fixed $`n`$ vanishes
after dividing by $`T`$. We take $`T\to\infty`$ first throughout.

## 2. Upper bound on loss

Use a fixed large cool-off time $`\sigma`$ in real time, with initially
unused channels eligible. Write $`q=a(1-e^{-\sigma/a})`$.
Given the history before each reveal, $`W_i`$ dominates an initial
good spell which is present with probability at least $`q`$ and has
law $`{\rm Exp}(b/a)`$ when present. Hence
```math
\mathbb E[Z_i^j\mid\text{past}]\le R_j=1-q j/(b+j),\qquad
\mathbb E[Z_i\mid\text{past}]\le r+(1-r)P_i .
```
Choose $`\sigma`$ so $`R_2<r`$. This is $`q>a(b+2)/[2(1+b)]`$, or
$`\sigma>a\log(2(1+b)/b)`$, and is possible since
$`1-2a/(b+2)<1-a/(b+1)=r`$. The condition is sufficient for this proof.
We do not claim that it is necessary. Also $`R_1<1`$.
The time spent bad on a visit is at most $`\sigma`$ and occurs only
if the following destination is too young at entry. Then the previous
$`m-1`$ durations sum to at most $`\sigma`$, apart from initial
visits which cost only an endpoint term. The indicator is bounded
by $`e^{2\sigma/a}`$ times the product of the previous $`m-1`$
squared $`Z`$'s. Conditioning successively from the last factor back,
and using the index shift just explained,
```math
w_T\le \sigma e^{2\sigma/a}R_2^{m-1}\nu_T+o_T(1).
\qquad\text{(26)}
```
The initial visit is harmless. Also $`q\mathbb E N\le 1+dT`$
by counting successful entries and subsequent failures.

For a product window starting at $`k_0`$, expand the difference from
$`r^m`$ by replacing factors from right to left. The term with
$`l`$ preceding factors is
```math
r^{m-1-l}\left(\prod_{j=k_0}^{k_0+l-1}Z_j\right)(Z_{k_0+l}-r),
\qquad 0\le l<m .
```
Condition before the last factor and bound its conditional mean
by $`(1-r)P_{k_0+l}`$. Multiplication by the preceding product
leaves $`m-l`$ single factors then $`l`$ squared factors.
To sum these positive upper bounds, shift the window start **back**
to $`k_0+l-m`$, paying a bounded endpoint error, and iterate the
conditional moment estimates. This gives
```math
z_T\le \left[r^m+(1-r)\sum_{l=0}^{m-1}
r^{m-1-l} R_1^{m-l} R_2^l\right]\nu_T+o_T(1).
\qquad\text{(27)}
```
For the initial conditioning in the expansion use windows starting
by $`T`$, so the inclusion event is already known. In particular no
independence of actual consecutive lengths is assumed.

The correction is $`O(m\max(rR_1,R_2)^{m-1})`$, exponentially smaller
than $`r^m`$. By the uniform bound on $`\nu_T`$ and (25)–(27),
$`\limsup_T|\nu_T-\nu_*|=O(r^m)`$. Thus for some $`\xi_1<r`$
absorbing polynomial factors and $`r^{2m}`$, the cool-off rule proves
```math
G-g_n\le c\nu_* r^m+O(\xi_1^m).\qquad\text{(28)}
```

## 3. Lower bound on loss

For the optimal rule, (25) and (28) imply
$`\limsup_T(w_T+z_T+|\nu_T-\nu_*|)=O(r^m)`$.
Couple each reveal by a fresh uniform, successful below
$`a(1-P_i)`$, and an independent fresh exponential of rate $`b/a`$
for the initial good spell if successful. Also form an ideal duration
$`Y_i`$ using the **same** exponential when the uniform is below $`a`$
and zero otherwise. Independent random variables for the further
selected trajectory complete the simulation of each visit. This is
valid by the conditional filter, so $`Y_i`$ are iid and future ideal
windows are independent of the history before their first reveal.
Writing $`L_i`$ for the actual initial good time (possibly zero),
```math
W_i=L_i+C_i\le Y_i+C_i,\qquad C_i\ge0 .
```
The extra time $`C_i`$ consists of bad time and good spells initiated
by natural recoveries while staying bad. Their expected number up
to $`T`$ equals $`\mathbb E B_T`$ by intensity 1. Each such spell
has mean $`1/d`$. To include the final unfinished visit bound the
remaining duration by the residual bound of §1, with constants
allowed to depend on $`n`$. Hence
```math
\mathbb E\sum_{i=1}^{N} C_i/T\le (1+1/d) w_T+o_T(1).\qquad\text{(29)}
```

For each length-$`m`$ window let $`U=\prod e^{-Y_i/a}`$ over it.
The conditional first two moments at the window start are
$`r^m`$ and $`r_2^m`$, with $`r_2=1-2a/(b+2)<r`$.
Choose $`r_2/r<\delta<1`$. Pathwise on the window,
```math
\prod Z_i\ge U-U^2/\delta^m
-\frac{\delta^m}{a}\sum C_i .
```
For $`U>\delta^m`$ the right hand side is nonpositive. Otherwise
use $`1-e^{-x}\le x`$. Sum over windows **ending** by index $`N`$
with the corresponding shift of at most $`m`$ for the bounded
ideal terms (and the factor $`\delta^{-m}`$ fixed at this stage).
Each extra time is counted at most $`m`$ times. Thus
```math
z_T\ge [r^m-(r_2/\delta)^m]\nu_T-
(m/a)\delta^m(1+1/d)w_T-o_T(1).
```
Use the bounds at the start of §3. This implies
$`\liminf_T z_T\ge \nu_* r^m-O(\xi_2^m)`$ for some $`\xi_2<r`$.
Dropping the nonnegative bad-time loss in (25) proves the matching
lower bound. All constants concern fixed $`a,c`$, with no uniformity
claimed as the fee tends to either endpoint.
