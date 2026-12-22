# Open questions

We state no new conjecture. These questions are left open by the [proofs](proof.md).

1. **The long-run average.** Does Conjecture 5 of [Jaiswal, Chattopadhyay and Varma](https://arxiv.org/abs/2201.02787v2) also fail for the average age, which is the paper's original aim? Undiscounted value iteration suggests that it does. In the three-state example with $`B=2`$, one unit arriving in every harvesting slot and $`h_{12}=h_{21}=3/10`$, there appears to be a reversal at $`(2,2,2,x,H_1)`$. The ages had to be capped for the computation:

   | example | state | smallest of the three gaps, ages capped at 30 / 45 / 60 |
   |---|---|---:|
   | three states, $`B=2`$, as above | $`(2,2,2,x,H_1)`$ | 0.886 / 0.887 / 0.887 |
   | three states, settings of §VI-C | $`(9,5,1,y,H_1)`$ | 0.431 / 0.483 / 0.493 |

   This is numerical evidence (`audit-opus/average.py`, `checks/threshold_loss.py`), not a proof. Only the first row has settled. It is the best target for a proof. For the average cost a reversal matters only at states that keep coming back, and both states in the table do. In the first example the best rule with a threshold in every state has average cost about 3.2252, against 3.2220 for the optimum. In the second the difference is about 0.0003 in 6.274.

   **For two channel states we have no evidence of a failure for the average cost.** An earlier version of this page listed a two-state example with a gap at $`(2,1,1,\text{bad},H_1)`$, which `average.py` still prints. That was not evidence. With $`B=2`$, a success leaves at most one unit at age 1, so this state can only be a starting state, and what one does there cannot change a long-run average. In that example the best threshold rule and the optimum have the same average cost in our computation, 5.36011. For the first row `average.py` prints $`(2,2,1,x,H_1)`$, which has the same defect. The state in the table has the same gap and does come back.

2. **The paper's own two-state channel.** It has success probabilities 0.9 and 0.4 and changes with probability $`1/10`$ per slot. Is a threshold always optimal for it, for every discount factor, battery and energy supply? Random searches by the first referee with unit costs found reversals when the channel changes with probability 0.01 or 0.02, and none at 0.05 or 0.1. That is weak evidence. With other success probabilities and costs a reversal did appear at 0.05.

3. **How much forecast is too much?** For a discount factor $`\alpha`$ let $`L_*(\alpha)`$ be the largest number such that a threshold is optimal after an optimal probe for every channel with

   ```math
   \mathrm{TV}(P_i,P_j)\le L\,|p_i-p_j|\quad\text{for all }i,j
   ```

   whenever $`L<L_*(\alpha)`$. Here $`\mathrm{TV}`$ is the total variation distance between the rows of the transition matrix, and all energy settings of equation (7) are allowed. From [stability.md](stability.md), $`L_*(\alpha)\ge(1-\alpha)^2/[2\alpha(2-\alpha)]`$. A three-state example has maximum pairwise ratio 8 at discount factor $`1/2`$ ([proof.md](proof.md), Section 3), so $`1/6\le L_*(1/2)\le8`$. The evidence does not suggest a value.

4. **When to probe.** Conjecture 4 of the paper, that probing is optimal exactly above some age, is not touched by our examples. A small floating-point scan of four models found no violation (`audit-opus/extra.py`). The first half of Conjecture 3, that the cost does not decrease when the age grows and the other coordinates are fixed, is not open: it is proved in [stability.md](stability.md).
