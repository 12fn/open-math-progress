# When is bold play best at every fortune under inflation?

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee followed every step, found no error and suggested three wording changes, which are applied. **Re-checked on our other machine by a separate AI session** (also Claude): it followed every step, including the one from single bets to all strategies, found no gap and asked for no changes. Its own exact search tried 80,634 other first bets at or near the boundary and found none better. It had no network access, so it did not check the quotations or the prior work. **One file has a different status:** the [other timing rule](before-growth.md) was written by the first referee and checked by three more AI sessions. Lean checks the core of the test under stated assumptions, see [below](#what-is-checked).

A gambler wants to reach a target, with no deadline. A bet wins with probability $`w`$ and pays a profit of $`r`$ times the stake. A loss costs the stake. After each bet the target grows by a factor $`1+\alpha`$, like a price under inflation. Only then is success checked. **Bold play** stakes everything, or just enough to reach the grown target on a win if that takes less.

Is bold play always the best way to reach the target? Robert W. Chen, Larry A. Shepp and Alan Zame (2004) conjectured that it is, when a win pays less than the stake ($`r<1`$) and the odds are fair or worse before inflation. [Chen, Shepp, Yi-Ching Yao and Cun-Hui Zhang (2005)](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Optimality.pdf#page=18) proved this for $`w\le1/2`$ and left $`1/2<w\le1/(1+r)`$ as a conjecture (§5, p. 137). Our [earlier page](../bold-play-under-inflation/README.md) had counterexamples and an exact test on part of that range, and this page settles the whole range.

**The answer is a yes-or-no test that needs one number:** the chance that bold play succeeds from one particular fortune. For payouts up to $`(\sqrt5-1)/2\approx0.618`$ the answer is always yes. For higher payouts it can be no, and then changing a single bet already does better.

**Links:** [proof](proof.md) · [other timing rule](before-growth.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

## The exact test

**Theorem 1.** Take $`0<\alpha<r<1`$ and $`1/2<w\le p=1/(1+r)`$. Measure fortune as a fraction of the current target. Let $`B_w(x)`$ be the probability that bold play ever succeeds from fortune $`x`$. Put

```math
 b=\frac{1+\alpha}{1+r},\qquad d=\frac{1-r}{r^2},\qquad q=1-w.
```

**Bold play is best at every fortune if and only if**

```math
 \boxed{\,b\ge r\quad\text{or}\quad q^2 B_w(d)\ge w(2w-1).\,}
```

Both equalities give **yes**. If both tests fail, there is a starting fortune where changing just the first bet helps. Bold can still be best at other fortunes.

The number $`b`$ is the least fortune from which one win can reach the grown target. The first condition, $`b\ge r`$, is the same as $`\alpha\ge r+r^2-1`$. When $`b<r`$, the only probability needed is the one starting at $`d`$. At each bold bet at most one outcome leaves play undecided. Following that outcome for $`n`$ bets gives an error at most $`w^n`$. A finite calculation need not recognize exact equality.

## Two examples with the same payout and inflation

Take $`r=3/4`$ and $`\alpha=1/6`$. Then $`b=2/3<r`$ and $`d=4/9=b^2`$. Starting at $`4/9`$, a bold win takes the fortune to $`2/3`$. Another takes it to one. Either loss wipes it out. So $`B_w(d)=w^2`$ exactly.

| Win probability | $`q^2 B_w(d)`$ | $`w(2w-1)`$ | Best at every fortune? |
|---|---|---|---|
| 0.55 | 0.06125625 | 0.055 | **Yes** |
| 0.57 | 0.06007401 | 0.0798 | **No** |

At **55%**, no strategy improves on bold play, even one that uses the whole betting history. At **57%**, take the starting fortune $`199/300`$ from the earlier page. Stake $`1/2`$ once, then play boldly. Success by bet seven has probability $`0.430405748451`$. Bold from the start gives less than $`0.429708`$ even if every path still alive after bet fifteen succeeds.

## The switch in win probability

**Theorem 4.** Fix the payout and inflation. If $`b\ge r`$, the answer is yes throughout. If $`b<r`$, there is exactly one switch $`w_c`$ between $`1/2`$ and $`p`$. Bold is best everywhere up to and including $`w_c`$. Above it, bold fails at some fortune.

In the examples the equality reduces to $`w(1-w)^2=2w-1`$. The switch lies between **0.55495 and 0.55496**. The change is in which strategy does best. A higher win probability still helps the gambler.

## The failure interval in inflation

**Theorems 5 and 8.** Fix the payout and win probability. Either bold is best everywhere at every inflation, or it fails exactly on one open interval

```math
 a_0<\alpha<a_*,\qquad a_*=r+r^2-1.
```

At fair odds before inflation, $`w=p`$, the interval starts at zero whenever $`a_*>0`$. At worse odds, any failure interval starts strictly above zero. At $`r=3/4`$ and $`w=0.57`$, bold is best everywhere for small enough inflation, fails at $`1/6`$, and is best everywhere again from $`5/16`$ onwards.

On $`0<\alpha<a_*`$ the switch decreases strictly as inflation increases. It is continuous from the left, with downward jumps to the right in every open subinterval. Its set of values has measure zero. [Section 11](proof.md#11-where-the-switch-moves-as-inflation-varies) gives an exact test for whether the failure interval exists.

## How much can a better strategy gain?

**Theorem 6.** Let $`G_*`$ be the supremum over starting fortunes of the increase in success probability over bold play. For $`b<r`$ put

```math
 \Delta=\max\{0,w(2w-1)-q^2B_w(d)\},\qquad
 m=\min\{j\ge0:b^j<(1-b)/(rb)\}.
```

Then

```math
 w^{2m+1}q\,\Delta\ \le\ G_*\ \le\
 \frac{(1+\alpha)wq}{\alpha b^2(2w-1)}\,\Delta.
```

One changed bet suffices for the lower bound. In the 57% example $`m=2`$ and $`\Delta=0.01972599`$. The construction starts at $`1252/2187`$, stakes $`3308/6561`$ once, and gains about $`0.00051037`$. The general upper bound here is loose, about $`0.544`$. The point of the two bounds is that **just above the switch the gain is of order $`w-w_c`$** for fixed payout and inflation.

**Theorem 7** gives converging tables for the best probability and gain. Taking the upper limit of the best first stakes in the tables gives an optimal rule that uses only the current fortune.

## What if success is checked before the target grows?

The same test decides. This includes the additional starting fortunes that this rule allows. See [before-growth.md](before-growth.md) and note its separate status.

## What is not known

* Is there always a starting fortune at which the largest gain is attained?
* Does the gain divided by $`w-w_c`$ have a limit at the switch?
* Is there a simple formula for the best stake where bold play fails?
* Nothing here covers odds better than fair before inflation, $`w>1/(1+r)`$.

More in [open questions](CONJECTURES.md).

## Proof and credit

* **The question, the model, the recursion for bold play and the comparison by one changed bet** are from the 2005 paper and the work it builds on.
* **The proof** bounds the loss due to inflation at fair odds. It then uses the classical theorem of Dubins and Savage (1965), that bold play is best without inflation, to carry comparisons to smaller win probabilities. This gives the missing direction of the test.
* **Part of the gain and strategy method was known.** Chen, Shepp, Yao and Zhang (2005), §4, gave uniform geometric two-sided approximations to the optimal value. Subtracting the bold probability gives bounds on the gain, also after taking suprema. [Christopher D. Long (15 December 2026), §6](https://hexagonmath.org/pdf/2612.02341v2) used the limsup of first stakes from finite tables for a different goal, minimizing expected time.
* **What we did not read:** the full text of the 2004 paper, a 1980 item by Chen and Zame on the same model, and the book by Dubins and Savage. The 1980 item may contain parts of this.
* Our limited search found no earlier statement of the full test, the switch, the failure interval or the linear order of the gain. We make no priority claim. Details are in [PRIOR_WORK.md](PRIOR_WORK.md).

## What is checked

**Lean** (4.33.1 with Mathlib) checks one statement: the test holds exactly when no single first bet beats bold play. It takes as assumptions the recursions, bounds and monotonicity of the bold probabilities, and the Dubins–Savage inequality without inflation. **Not in Lean:** that the bold probability satisfies these assumptions, the step from one bet to arbitrary strategies, the switch, the failure interval, the gain, the optimal rule, and the other timing rule. These have written proofs only. See [lean/faithfulness.md](lean/faithfulness.md).

From this folder, run `bash verify.sh`. It needs Python 3 with its standard library, no network, and takes under a minute.

| Program | What it checks |
|---|---|
| [checks/examples.py](checks/examples.py) | Every number in the two examples, the bracket for the switch and both improving bets, in exact arithmetic. |
| [checks/timing.py](checks/timing.py) | The [other timing rule](before-growth.md) at twelve games, in exact arithmetic. |
| [checks/one_step.py](checks/one_step.py) | A search for a better first bet in 150 random games that pass the test. It finds none. In 30 games that fail, the bet built in the proof has the predicted gain. Floating point, an illustration only. |
| [lean/run.sh](lean/run.sh) | The Lean files. Needs `lean` on the path and `FC` set to a built formal-conjectures project with Mathlib. Otherwise it reports that it was skipped. |

The programs in [audit-opus/programs/](audit-opus/programs/) are the referee's. They are not part of `verify.sh`, and some need mpmath or a C++ compiler.
