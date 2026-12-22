# Bold play under inflation is not always optimal

> **Checking status (22 December 2026):** both counterexamples are checked in exact arithmetic and in Lean. Lean also checks the open region of failures and the fair-odds case, for any function satisfying the paper's recursion. The optimality half of the criterion near w = 1/2 and the results at the two ends of the range have written proofs on this page. A [later page](../bold-play-exact-region/README.md) proves the criterion on the whole range, with its own status. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which confirmed the counterexamples with its own program, found one missing step in the proof (now filled in) and asked for credit and wording changes. **Re-checked on our other machine by a separate AI session** (also Anthropic Claude): it went through the whole written proof, found no error, confirmed the predicted failure exactly at 345 grid points, and found no failure in numerical tests where none is predicted. **No human expert has reviewed it.**

A gambler wants to reach a target. Each bet pays net odds $r$ and wins with probability $w$. **After each bet, won or lost, the target grows by a factor $1+\alpha$, and only then is success checked: the gambler must reach the grown target.** *Bold play* always stakes everything, or just enough to reach the grown target with a win if that is less. With the fortune $f<1$ measured as a fraction of the current target, that stake is $`\min\{f,(1+\alpha-f)/r\}`$.

Robert W. Chen, Larry A. Shepp, Yi-Ching Yao and Cun-Hui Zhang, *On Optimality of Bold Play for Primitive Casinos in the Presence of Inflation*, Journal of Applied Probability 42 (2005), 121–137, [§5, p. 137](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/E72E029975CA4119567F7EA529BBD680/S0021900200000103a.pdf/x.pdf#page=17), write

> Thus, we conjecture that the bold strategy is optimal for $`0<\alpha<r<1`$ and $`\tfrac12<w\le 1/(1+r)`$.

"Optimal" means that it maximizes the probability of ever reaching the target, from every starting fortune. The conjecture goes back to Chen, Shepp and Zame, [*A bold strategy is not always optimal in the presence of inflation*](https://doi.org/10.1239/jap/1082999089), J. Appl. Probab. 41 (2004), 587–592, who stated it for all $w\le1/(1+r)$ (Conjecture 1). The 2005 paper proved the part $w\le\tfrac12$ and restated the rest.

**The remaining part is false.**

## A counterexample

Measure fortunes as a fraction of the current target. Take payout $r=3/4$, inflation $\alpha=1/6$, win probability $w=57/100$ and starting fortune $199/300$. Stake one half once, then play boldly. The probability of success by play 7 is exactly **0.430405748451**. Playing boldly from the start succeeds with probability **below 0.429708**, even if every path still alive at play 15 is counted as a success.

A second example has $(r,\alpha,w)=(7/10,7/50,587/1000)$, with a gain above 0.0022.

The effect is small. In both examples our numerical estimates put the largest possible gain over bold play, from any starting fortune, below 0.3 percentage points. Elsewhere in the failure region it can be many orders of magnitude smaller.

## Parameter results

Put $\beta=(1+\alpha)/(1+r)$ and $d=(1-r)/r^2$, and let $B(x)$ be the probability that bold play eventually succeeds from fortune $x$.

1. **An open set of failures.** In the conjectured range, bold play fails whenever
```math
\beta<r\quad\text{and}\quad (1+\alpha)\,w(2w-1)>(1-w)^2 d.
```
2. **Fair odds.** When $w=1/(1+r)$, bold play fails for every $`0<\alpha<r^2+r-1`$.
3. **An exact criterion near $`w=\tfrac12`$.** For every $`0<a<1`$ there is an explicit $\epsilon(a)>0$ such that, whenever $`a\le\alpha<r<1`$, $`\tfrac12<w\le1/(1+r)`$ and $w\le\tfrac12+\epsilon(a)$, bold play fails if and only if
```math
\beta<r\quad\text{and}\quad (1-w)^2 B(d)<w(2w-1).
```
The "if" part holds throughout the conjectured range. The proof here of the "only if" part needs $w$ close to $`\tfrac12`$. The [later page](../bold-play-exact-region/README.md) removes that condition. The constant is small, about $7\times10^{-5}$ at $a=1/2$.
4. **Two ends of the range.** For fixed $\alpha>0$ and $r$ close enough to 1, the criterion covers every $w$ in the range, and there is a single switch from optimal to not optimal. For fixed $`r<1`$, bold play is optimal over the whole range once inflation is close enough to $r$. For fixed $\alpha$, the share of the $w$-range on which bold play is optimal tends to 0 as $r$ tends to 1, so near even payouts the conjecture fails on almost the whole range of $w$.

The full classification is now on a [later page](../bold-play-exact-region/README.md): the criterion in item 3 is exact on the whole conjectured range. Proofs of the results above are in [proof.md](proof.md). [CONJECTURES.md](CONJECTURES.md) records the question that was open here.

## Prior work and credit

- **The method has a precedent.** Chen, Shepp and Zame (2004) already compared a smaller first bet followed by bold play with bold play from the start, and found failures for payout $r>1$. We use the same comparison for $`r<1`$. The 2005 paper gives the recursion for $B$ and the one-step test that we use.
- **Bold play is optimal at some fortunes.** The 2005 paper proves this for a list of special starting fortunes in the conjectured range. Our examples start elsewhere, so there is no conflict.
- **Finite deadlines.** [Yao (2007)](https://doi.org/10.1239/jap/1175267173) shows that bold play can fail for $`r<1`$ with a finite deadline and no inflation. That does not decide the case without a deadline.
- **Discounted casinos.** In a different model, where the reward shrinks with time and the fortune does not, [Chen (1977)](https://doi.org/10.1007/BF00535184) found that bold play can fail for $w>\tfrac12$, and [Chen and Zame (1979)](https://doi.org/10.1007/BF00535498) proved that it is optimal for the remaining payouts. The golden-ratio payout $(\sqrt5-1)/2$ is the boundary between the two, and the condition $`\beta<r`$ here also needs $r$ above it. We consulted both papers.

We found no earlier counterexample or claim for the case settled here, but citation searches were incomplete. We make no priority claim.

## What is checked

- `check.py` verifies both counterexamples in exact arithmetic, and `mutate.py` confirms that altered numbers are rejected. Both need only Python 3.
- Lean 4 (4.33.1 with Mathlib) checks both counterexamples, with the success probability defined as the limit of the finite-horizon recursion. That this limit is the probability of ever reaching the target is a standard argument given in words. It also proves that any function bounded by one, equal to one at the goal and satisfying the paper's bold recurrence admits a strictly better legal first bet throughout the open set and at fair odds. That the bold success probability is such a function is a paper argument. See [lean/faithfulness.md](lean/faithfulness.md).
- Lean also proves the failure half of the criterion in item 3, for all parameters in the conjectured range. On this page the optimality half, the results at the two ends of the range and the asymptotics have written proofs only. The [later page](../bold-play-exact-region/README.md#what-is-checked) has a Lean proof of the one-step form of the criterion, under stated assumptions.

```sh
python3 check.py
python3 mutate.py
bash verify.sh   # also runs Lean; needs `lean` on PATH and FC set to a built project with Mathlib
```
