# Open questions

None of this is used in the [proof](proof.md), and we have no numerical evidence for either answer to questions 1 to 3.

## 1. Is the largest gain attained?

Where bold play fails, let $`G_*`$ be the supremum over starting fortunes of the gain of the best strategy over bold play. Is there always a starting fortune with exactly this gain?

* **Proved:** from each fortune some strategy attains the best probability ([Theorem 7](proof.md#9-exact-value-best-gain-and-an-optimal-rule)). Tables give $`G_*`$ to any accuracy.
* **Not settled:** the gain is a difference of two functions that both jump, so the usual compactness argument does not apply.

## 2. Does the gain have a slope at the switch?

Fix payout and inflation, with $`b<r`$. [Theorem 6](proof.md#8-gain-in-the-failure-region) puts $`G_*`$ between two positive multiples of $`w-w_c`$ just above the switch. Does $`G_*/(w-w_c)`$ have a limit as $`w`$ decreases to $`w_c`$?

## 3. Is there a simple formula for the best stake?

In the failure region the optimal rule is given as an upper limit of stakes from tables. We know no closed form for the stake, and no bound on how fast the stakes in the tables settle.

## 4. Odds that are better than fair before inflation

Everything here needs $`w\le1/(1+r)`$. The 2005 paper notes on p. 137 that the optimality of bold play had not been studied for $`w>(1+\alpha)/(1+r)`$, as far as its authors knew. The test on this page says nothing for $`w>1/(1+r)`$. The proof uses the Dubins–Savage theorem, which needs odds that are fair or worse.

## Tempting statements that are false

* *If bold play fails at some inflation, it fails at every higher one.* At $`r=3/4`$ and $`w=0.57`$ it fails at $`\alpha=1/6`$ and is best everywhere again from $`\alpha=5/16`$ on.
* *At a fixed win probability below fair odds, bold play fails once there is any inflation.* At the same $`r`$ and $`w`$ it is best everywhere for small enough inflation.
* *The switch moves continuously with inflation.* It jumps down in every open interval of inflations below $`a_*`$ ([Theorem 8](proof.md#11-where-the-switch-moves-as-inflation-varies)).
* *Whenever bold play is best, $`B(x)+B(y)\le1+B(x+y-1)`$ holds for $`x,y<1\le x+y`$.* This would shorten the proof. It fails at $`r=1/2`$, $`\alpha=1/5`$, $`w=2/3`$ ([section 10](proof.md#10-why-the-two-cases-use-different-overflow-estimates)).
