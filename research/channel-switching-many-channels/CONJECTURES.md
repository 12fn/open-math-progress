# Open questions and patterns

Notation is that of [README.md](README.md). "The timers" are the cool-off and the call gap defined there.

## Open

1. **Conjecture: the timers fail for every finite number of channels above two.** For identical channels, $`n>3`$ and $`0<c<\gamma^2`$, neither a constant cool-off nor a constant call gap is optimal. *Evidence:* this is proved for $`n=3`$ ([Theorem 3](timing.md)), and with more channels there are more beliefs to react to. That is weak evidence. By [Theorem 4](rate.md) the loss of a long enough cool-off is much smaller than $`G-g_n`$ when $`n`$ is large, so numerical tests would need high precision.
2. **Does the threshold fall as the other beliefs rise?** For identical channels the best rule leaves a bad channel when the largest belief reaches $`\theta(S)`$, where $`S`$ lists the other hidden beliefs. Is $`\theta`$ decreasing in each of them?
   *Numerical pattern, not a proof:* with three channels, in the referee's floating-point computations at 35 pairs $`(\gamma,c)`$, the threshold fell as the second belief rose. These runs only cover the states that the best cycle visits. They say nothing about other states or about more channels.
3. **The exact range where the largest belief misleads.** For channels that are good equally often but change at different speeds, the [proposition](unequal.md#the-choice-of-destination-fails-by-itself) covers the fees $`a(2k+\kappa)/3\le c<ak`$. For which fees does every largest-belief rule earn less than the optimum? *One numerical example outside the range:* for rates $`(1,1),(1,1),(10,10)`$ and $`c=1/20`$ the referee's time grid gives 0.693 against 0.674.
4. **A simple rule for different speeds.** [Theorem 6](unequal.md) gives the best rule by a recursion. We know no simple description of where it goes next.

## Settled

| Pattern | Status |
|---|---|
| For identical channels, stay on good and use a fixed cycle | Proved for all $`n\ge2`$ and $`0<c<\gamma^2`$, and under discounting for every positive fee. [Proof](proof.md) |
| With the other beliefs fixed there is a threshold in the largest | Proved, [§4](proof.md#4-exact-value-and-rule-including-continuous-time) |
| A constant threshold on the largest belief is enough | True for two channels, by the [earlier page](../channel-switching-optimal-policies/README.md). False for three, by [Theorem 3](timing.md) |
| The second belief matters for the timing with three channels | Proved, as a consequence of Theorem 3 |
| The loss against the limit $`G`$ decays geometrically in $`n`$ | Proved with the leading constant, for fixed $`\gamma`$ and $`c`$, in [Theorem 4](rate.md) |
| The largest belief is the right choice for channels with different speeds | False, even if all are good equally often. [Theorem 5 and the example](unequal.md) |
