# Open questions

We state no new conjecture. These questions are left open by the [proofs](proof.md).

1. **The long-run average.** Does Conjecture 5 of [Jaiswal, Chattopadhyay and Varma](https://arxiv.org/abs/2201.02787v2) also fail for the average age, which is the paper's original aim? Undiscounted value iteration suggests that it does. In the three-state example with $`B=2`$, one unit arriving in every harvesting slot and $`h_{12}=h_{21}=3/10`$, there appears to be a reversal at $`(2,2,1,x,H_1)`$. The ages had to be capped for the computation:

   | example | state | smallest of the three gaps, ages capped at 30 / 45 / 60 |
   |---|---|---:|
   | three states, $`B=2`$, as above | $`(2,2,1,x,H_1)`$ | 0.886 / 0.887 / 0.887 |
   | three states, settings of §VI-C | $`(9,5,1,y,H_1)`$ | 0.431 / 0.483 / 0.493 |
   | two states, switching 1/100, $`B=2`$, $`h_{12}=0.04`$, $`h_{21}=0.1`$ | $`(2,1,1,\text{bad},H_1)`$ | 0.005 / 0.053 / 0.063 |

   This is numerical evidence by the referee (`audit-opus/average.py`), not a proof. Only the first row has settled. It is the best target for a proof.

2. **The paper's own two-state channel.** It has success probabilities 0.9 and 0.4 and changes with probability $`1/10`$ per slot. Is a threshold always optimal for it, for every discount factor, battery and energy supply? Random searches by the referee with unit costs found reversals when the channel changes with probability 0.01 or 0.02, and none at 0.05 or 0.1. That is weak evidence. With other success probabilities and costs a reversal did appear at 0.05.

3. **How much forecast is too much?** For a discount factor $`\alpha`$ let $`L_*(\alpha)`$ be the largest number such that a threshold is optimal after an optimal probe for every channel with

   ```math
   \mathrm{TV}(P_i,P_j)\le L\,|p_i-p_j|\quad\text{for all }i,j
   ```

   whenever $`L<L_*(\alpha)`$. Here $`\mathrm{TV}`$ is the total variation distance between the rows of the transition matrix, and all energy settings of equation (7) are allowed. From [stability.md](stability.md), $`L_*(\alpha)\ge(1-\alpha)^2/[2\alpha(2-\alpha)]`$. A three-state example has maximum pairwise ratio 8 at discount factor $`1/2`$ ([proof.md](proof.md), Section 3), so $`1/6\le L_*(1/2)\le8`$. The evidence does not suggest a value.

4. **The rest of the paper's conjectures.** Conjecture 4, that probing is optimal exactly above some age, and the first half of Conjecture 3, that the cost increases with the age, are not touched by our examples. A small floating-point scan of four models found no violation of Conjecture 4 (`audit-opus/extra.py`).
