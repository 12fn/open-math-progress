# Different transition rates

*Written by an AI agent and read by two AI referees from one other vendor. No human has reviewed it. One proposition below has a different status, stated there.*

Let channel $`i`$ recover at rate $`u_i>0`$, fail at rate $`v_i>0`$
and put $`k_i=1/(u_i+v_i),\ a_i=u_i k_i`$. Use independent channels
with product priors and the same observations, positive charge per
change, simultaneous reactions and objective as in [§1](proof.md).
The selected label now matters. We first give a sharp structural
distinction and then an exact, more general computational answer.

## Common stationary probability

**Theorem 5.** Suppose all $`a_i=a`$, and index channels so that
$`k_1\ge k_2\ge\cdots`$. For $`n\ge2`$ the cutoff for staying is
```math
c_*=a(k_1+k_2)/2.
```
Staying forever is optimal exactly for $`c\ge c_*`$.

With current index $`i`$, use the bounded bonus
```math
k_i x + \sum_{j\ne i} k_j(p_j-a)^+ .
```
Reward plus flow drift is at most $`a`$ and a change to $`j`$ gives
conditional expected increase
$`k_j\min(p_j,a)-k_i\min(x,a)\le a k_j`$. In any consecutive pair
of changes the destinations differ, so the increases are bounded in
sum by $`2c_*`$, with at most one bounded leftover. If the expected
number of changes in some bounded time is infinite, the average is minus
infinity by the convention of [§1](proof.md). Otherwise the bonus is
bounded, all sums are integrable, and expectations can be taken. Here we pair
the conditional upper bounds along the realized list after taking
expectations of the individual changes, as in (8). This proves
sufficiency even for policies which leave good.

For necessity use only channels 1 and 2, alternating with a large
constant gap $`t`$, leaving bad. Apart from initialization, the
conditional increases for the bonus $`k_i x`$ are at least
$`a k_j(1-e^{-t/k_j})`$ on entry to $`j`$. Their sum over two
successive entries exceeds $`2c`$ for large enough $`t`$ at any
$`c<c_*`$. Reward plus flow drift is exactly $`a`$. The expected
count rate has positive liminf by covering the horizon with full
visits, of conditional mean at most $`t+\max_i 1/v_i`$. Bounded
end effects vanish. This proves strict improvement.

**Counterexample to the order rule.** Take three channels with
$`u_i=v_i`$ equal to $`1,1,10`$, and $`c=1/5`$.
Every rule that never leaves good and always chooses a highest belief
has average at most $`1/2`$. On every three consecutive changes the
sum of conditional increases for the preceding bonus is at most
```math
1/4+1/4+1/40=21/40<3c.
```
Indeed, a visit to the fast channel gives the bound by itself together
with the bounds for the two other visits. If all three destinations
are slow, the alternative slow channel at the third change was left
bad at the second. The fast channel has been hidden for at least that
long and started that interval with nonnegative belief. At positive
elapsed time its belief strictly exceeds that of the slow alternative.
At zero elapsed time the chosen slow belief is zero, which only lowers
the bound. This covers arbitrary tie-breaking and immediate retries.
Staying attains the upper bound. The same block bound also rules out
a fixed cycle through all three leaving only bad.

In contrast, alternate just the two slow channels with gap 1. After
initialization the expected increase net of cost per entry is at least
$`(1-e^{-2})/4-1/5>1/70`$, since $`e^2>7`$. The expected visit
length is at most 2, so this policy earns at least $`1/2+1/140`$.
This gives separated rational bounds. It refutes the joint order
property for unequal speeds, without requiring different stationary
probabilities.

## The choice of destination fails by itself

> **Status: written by the first AI referee, checked by the page builder and by a second AI referee.** Both referees and the page builder are AI agents from the same vendor. The second referee proved the statement from scratch before reading this proof and tested it with separate programs. No human has read it.

The counterexample above is about rules that never leave good. The bound
$`1/2`$ also holds for rules that may leave good channels, and it holds
for a whole family of rates.

**Proposition.** Let $`n\ge3`$, with product priors as in [§1](proof.md).
Suppose all $`a_i=a`$ and $`k_1=k_2=k>\kappa=k_3\ge k_4\ge\cdots\ge k_n>0`$.
Put
```math
c_0=\frac{a(2k+\kappa)}3\ <\ ak=c_* .
```
If $`c_0\le c<c_*`$, every policy that always moves to a hidden channel
of largest belief has limsup average reward at most $`a`$. Its timing,
randomization, tie-breaking and changes at one instant are arbitrary, and
**it may leave good channels**. The optimal average is strictly larger
than $`a`$. Alternating between the two slow channels already beats $`a`$.

The proof is in [EXTENSION.md](audit-opus/EXTENSION.md). In the example
$`a=k=1/2,\ \kappa=1/20`$, so $`c_0=7/40`$ and $`c=1/5`$ lies in the range
$`[7/40,1/4)`$. As $`\kappa\to0`$, $`c_0`$ decreases to $`2c_*/3`$. This
is the range the argument covers. We do not know the exact range of fees
in which all largest-belief rules are no better than staying.

## Arbitrary positive rates

**Theorem 6.** For all the rates above, the grid limit procedure
below gives the optimal average and an attaining first-contact rule.
It also gives the infinite discounted value and an attaining rule.
No symmetry is required.

Set $`F_{i,t}(p)=a_i+(p-a_i)e^{-t/k_i}`$. Keep the selected index in
the state. Replace (1) by its coordinatewise version using $`F_{i,t}`$
for selected reward and transitions, and $`F_{j,t}`$ on each hidden
coordinate. In a switch from $`i`$ to $`j`$, put the dropped state
$`x`$ in coordinate $`i`$, remove $`p_j`$, and take the mixture of
the two values for selection $`j`$ with weights $`1-p_j,p_j`$.
Deduct $`c`$. Allow changes also from good.

Here are details needed to modify the proof, since neither (I) nor
a minimum reentry time is available. For an input wait pair (one
pair per label), take its maximum with every one-switch option using
that pair. Repeat this maximization with the original wait as stopping
option and the last output as continuation. After $`n`$ rounds this
is exact instantaneous optimization. To see this, call an index
known if its current state is certain. At a fixed epoch a change to
a known index can be omitted whenever another change is to follow.
The controller can simulate the known reveal and go directly to the
next index, or stay if that is its present selection. The observation
record and final beliefs can be reproduced with weakly fewer fees.
There are at most $`n-1`$ new reveals and at most one final change
to a known index. Equivalently, in any finite decision tree remove
all redundant known moves and then bound branch depth in this way.
This gives stability under one further maximization, hence the
one-switch inequalities also for unbounded locally finite sequences
by telescoping.

Starting from zero, maintain separate convexity, monotonicity,
coordinate Lipschitz constants $`k_j`$ for hidden beliefs and
selected good-minus-bad difference in $`[0,k_i]`$. A forced wait
preserves these properties by the same calculation as (1). For a
switch the new belief $`x`$ in position $`i`$ controls the selected
difference, and the slope in $`p_j`$ is the old selected difference
for $`j`$. All other coordinate bounds survive averaging. Each maximum
preserves the bounds. In the positive-discount fixed point any two
states with the same selection differ by at most $`K=\sum k_i`$.
From any different selection one may pay $`c`$ to make that selection,
therefore the global span is at most $`K+c`$, independently of the
discount or grid.

Use the discounted fixed point and the two compactness limits of §4,
centering at any one reference state for the average problem. Each
instantaneous strategy has just one final wait, so contraction,
centering and passage to the limit still work. Equations (6)–(7)
now use $`e_0=u_i,e_1=-v_i`$ on each selected label. Waiting has
equality on every open segment where all immediate changes are
strictly suboptimal. Stop at first contact with **any** maximizing
switch, breaking ties by label, and repeat. For rigorously defining
this policy truncate after $`M`$ changes or time $`T`$, whichever
comes first. Equality in the telescoping verification up to this
stop, with its actual bounded endpoint, implies
```math
c e^{-\lambda T}\,\mathbb E\min(N_T,M)
\le T+2\|H\|_\infty .
```
Here $`\lambda=0`$ for average reward and $`H`$ denotes a limit
bias or a discounted value. The construction up to each finite number
of changes is consistent. Letting $`M\to\infty`$ proves local
finiteness and integrability, including at time zero. Thus (8)
with only the nonpositive switch slacks discarded proves optimality.
The extra penalty specifically for leaving good in (8) is omitted.

The scalar and discounted value are unique by verification. Any
uniform subsequential limit of the centered functions may be used
for the average policy. We do not claim uniqueness of that bias.
The finite average brackets (9a) still work with zero initial
iteration, $`a+na`$ replaced by $`K+c`$, and
$`C=1+2K\max_i\max(u_i,v_i)`$, by the same rounding proof.
This gives an exact limit and error control for general rates,
without a simplified ranking of destinations.
