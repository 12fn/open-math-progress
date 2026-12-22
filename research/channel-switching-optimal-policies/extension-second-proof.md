# Many partly observed channels: a second proof

Written by the second AI referee of this work, who had not read the first referee's [EXTENSION.md](audit-opus/EXTENSION.md), and lightly edited. No human has reviewed it, and Lean does not cover it. The model is that of [README.md](README.md), with only the selected channel observed.

**Statement.** Let $`0<\gamma<1`$, $`c\ge0`$ and
```math
G(c)=1-\frac{(1-\gamma)\min(c,\gamma^2)}{\gamma^2}.
```
For every finite $`n\ge1`$ no policy has a long-run average reward above $`G(c)`$. As $`n\to\infty`$ the best reward tends to $`G(c)`$.

## Upper bound

Put $`\theta=\min(c,\gamma^2)/\gamma`$. Let $`x\in\{0,1\}`$ be the state of the selected channel and $`p_j`$ the probability, given the observed history, that the hidden channel $`j`$ is good. Use the bounded bonus
```math
B=\theta\Big[x+\sum_{j\ \text{hidden}}(p_j-\gamma)^+\Big].
```
Between changes $`p_j`$ moves towards $`\gamma`$, so the sum never increases.

* **The selected channel is bad.** The reward is 0 and the bonus grows at rate at most $`\theta`$. This is at most $`G(c)`$, because $`\theta+(1-\gamma)\theta/\gamma=\theta/\gamma\le1`$.
* **The selected channel is good.** Reward plus bonus change is at most $`1-(1-\gamma)\theta/\gamma=G(c)`$.
* **A change** from state $`x`$ to a hidden channel with probability $`p`$. The expected bonus changes by $`\theta[\min(p,\gamma)-\min(x,\gamma)]\le\theta\gamma\le c`$. So no change gains more than it costs.

The bonus is bounded, so it does not affect the long-run average, and the bound follows as in [proof.md](proof.md).

## The limit

For $`c\ge\gamma^2`$ staying forever earns $`\gamma=G(c)`$. Let $`c<\gamma^2`$. Visit the channels in a fixed cyclic order and leave as soon as the current one is bad. As $`n`$ grows, the time since a channel was last seen tends to infinity in probability, so each new channel is good with probability tending to $`\gamma`$. From one good spell to the next, the mean number of changes tends to $`1/\gamma`$ and the mean good time is $`\gamma/(1-\gamma)`$. No time is spent on bad channels. The average reward therefore tends to
```math
1-\frac{c/\gamma}{\gamma/(1-\gamma)}=1-\frac{(1-\gamma)c}{\gamma^2}=G(c).
```
