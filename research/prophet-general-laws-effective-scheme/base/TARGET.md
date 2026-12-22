## 4. An all-capacity prophet formula

**Target.** Determine the infimum of optimal online expected reward divided by expected realized top-$`k`$ sum over finite independent weighted Bernoulli lists, known laws, worst fixed order, $k\ge1$. Prove the following precise reduction, or an equally effective sharp formula. Start the backward marginal vector at $(1,0,\ldots,0)$, representing a limiting jackpot. For $j=1,\ldots,k-1$, record $t_j$ equal to the current $`j`$th marginal. Process an independent count $X_j$ of offers at that price by shifting the tail after coordinate $j$ right by $X_j$, padding with $t_j$, then averaging. Record the final $t_k$ and prepend $k$ sure offers at that price. Minimize
```math
\frac{\sum_{j=1}^k t_j}
{1+k t_k+\sum_{j<k}(t_j-t_{j+1})\,\mathbb E\min(k,X_1+\cdots+X_j)}
```
over counts each a deterministic shift plus at most $k$ independent binomials, allowing Poisson limits and capping at $k$. Require effective two-sided approximation for each $k$.

**Why it extends.** [ORdős 59](https://ordos-problems.github.io/problems/kunit-prophet-onl-off-adversarial.html) explicitly includes weighted Bernoullis. [Jiang–Ma–Zhang](https://arxiv.org/abs/2107.02058) distinguish fluid and realized benchmarks. [Stock-based thresholds](https://arxiv.org/abs/2608.12073) restrict the policy. I found no equivalent sharp reduction in [their citation neighborhood](https://api.openalex.org/works?filter=cites:W4399286188). This could give specialists a finite accuracy guarantee without guessing the worst horizon. The [base §§3–4](../../sweeps/prophet-three-choice/proof.md) are the reusable parts. The audit independently confirmed the finite ceiling and left parts of the sharp proof unverified.

1. Reprove increasing-price worst order and the polyhedral vertex argument for $k$ marginal coordinates. Strict separation of positive adjacent marginals for interior probabilities permits one tie per lower price and increasing tie indices. Insert empty blocks for skipped indices.
2. Condition the highest block on its first success as in §4. Fold the remaining suffix into block one. Marginal shifts are linear after a tie, and all price drops sum to at most one. Check that the lost capped-count premium pays for the change in every deficit simultaneously. Reverse the reduction with an offer of size $J$ at probability $1/J$ and let $J\to\infty$.
3. Only masses $0,\ldots,k-1$ of each count matter. At fixed trial count fix these coefficients of its probability generating polynomial and maximize the coefficient of $z^k$. Factor off zero roots and repeated copies. If more than $k$ distinct negative roots remain, perturb the simple factor by $\pm\epsilon z^{k-s}(1-z)$ for zero multiplicity $`s<k`$. Check normalization and real-root preservation. Compare [Mattner on moment constraints](https://arxiv.org/abs/2204.06040). Bound large means by saturation, large multiplicities at bounded mean by Poisson approximation, and propagate the errors through the ratio.

**Counts as success only if** both inequalities, approximating finite instances and a certified terminating error rule hold for every $k$. Arbitrary unbounded block lengths with no error control do not qualify. The unrestricted-law version of ORdős 59 remains a separate goal.

<a id="target-5"></a>

