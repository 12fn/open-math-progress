# Many unreliable channels, one visible: where to switch, and when

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee followed every proof, compared the claims with separate numerical programs, found no gap and asked for corrections to wording and scope, all applied since. **Re-checked on our other machine by a separate AI session:** a second referee, also Claude, read the corrected text, went through every proof again and found one false sentence outside the theorems and some wording to correct, applied since. The [proposition on largest-belief rules](#the-choice-of-destination-fails-by-itself) was written by the first referee, and the second one proved it separately before reading that proof. **Lean checks only the algebra behind the choice of channel,** see [below](#what-lean-proves-and-what-it-does-not).

**You use one of several channels that turn good and bad at random. You see only the one you use, and every change costs something.** We prove that with any number of identical channels some best rule never leaves a good channel and, on leaving a bad one, always takes the channel most likely to be good. That means visiting them in a fixed cycle. The best moment to leave is less simple: with three channels, neither of the two natural timers is optimal, though one of them comes very close. If the channels change at different speeds, going to the most likely channel can be the wrong choice.

This continues [our page on two channels](../channel-switching-optimal-policies/README.md) and answers the first two of its open questions.

**Links:** [proof of Theorems 1 and 2](proof.md) · [three channels, Theorem 3](timing.md) · [many channels, Theorem 4](rate.md) · [unequal rates, Theorems 5 and 6](unequal.md) · [second derivations and scope of the Lean proofs](CHECKS.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Each channel is *good* or *bad*. You earn 1 per unit of time while your channel is good and nothing while it is bad. The channels change on their own, independently, and each is good a fraction $`\gamma`$ of the time. The unit of time is the average time a bad channel needs to recover. Every change costs $`c`$. You want the largest long-run average of earnings minus costs.

You cannot see the other channels, but you can work out how likely each of them is to be good. Call this probability its *belief*. A channel you left bad has belief 0 at that moment, and the belief climbs back towards $`\gamma`$. So the channel you left longest ago is the best bet.

**Where to go.** For identical channels this simple idea is right. Wang, Nazarathy and Taimre, who introduced the model, built it into their rules. We show that nothing is lost by doing so.

**When to go.** Their two rules are timers. Both visit the channels in the fixed cycle, leave only a bad channel, and leave as soon as the timer permits.

* **Cool-off $`s`$:** do not return to a channel until a time $`s`$ has passed since you last left it. Once every channel has been visited, this is the same as leaving when the largest belief reaches a fixed level.
* **Call gap $`s`$:** do not change again until a time $`s`$ has passed since the last change.

With two channels the timers coincide and are optimal. With three, both are beaten. A failed try leads on to the next channel in the cycle, so the best moment to leave depends on the second belief as well as on the largest.

## Exact statements

**Model.** There are $`n\ge2`$ independent channels. Each turns good at rate $`1`$ and bad at rate $`(1-\gamma)/\gamma`$, with $`0<\gamma<1`$. Only the selected channel is observed, continuously. The average reward is

```math
\liminf_{T\to\infty}\frac1T\,\mathbb E\left[\int_0^T(\text{state of the selected channel})\,ds-c\,N_T\right],
```

where $`N_T`$ counts changes up to time $`T`$. **Every change is charged, including successive changes at one instant.** All rules that do not look into the future compete. They may use the whole history and extra randomness, and may leave good channels. The number of changes in a bounded time must be finite.

Staying with one channel forever earns $`\gamma`$, and by the [earlier page](../channel-switching-optimal-policies/README.md) this is optimal exactly when $`c\ge\gamma^2`$. The new range is $`0<c<\gamma^2`$.

### Theorems 1 and 2: where to go

**Theorem 1.** For every $`n\ge2`$ and $`0<c<\gamma^2`$ there is an optimal rule for the average reward that never leaves a good channel and, when it leaves a bad one, goes to a hidden channel with the largest belief. The channels can be visited in a fixed cycle.

**Theorem 2.** The same holds for discounted reward $`\mathbb E[\int_0^\infty e^{-\lambda t}x_t\,dt-c\sum_\ell e^{-\lambda t_\ell}]`$, for every discount rate $`\lambda>0`$ and every fee $`c>0`$. Here $`x_t`$ is the state of the selected channel and $`t_\ell`$ are the times of the changes.

This says that such an optimal rule exists. For the average reward other rules can be equally good, for example rules that waste a little at the start.

**The moment to leave** is also described. While the channel is bad, leave as soon as the largest belief $`p`$ reaches a threshold $`\theta(S)`$ that depends on the list $`S`$ of the other hidden beliefs. The function $`\theta`$ comes from a convergent recursion, and [formula (9a)](proof.md#6-finite-computations-for-the-average-value) gives upper and lower bounds for the best average that shrink to it. There is no closed formula.

### Theorem 3: three channels need more than a timer

For $`n=3`$ and every $`0<c<\gamma^2`$, the best cool-off and the best call gap both earn strictly less than the optimum. So no constant level for the largest belief is optimal, and $`\theta`$ really depends on the second belief.

#### How much do the timers lose?

Very little, for the cool-off. Theorem 3 only proves that the loss is positive. The numbers here are the referee's, in floating point and **not certified**. Over 35 pairs $`(\gamma,c)`$ the best cool-off lost at most about $`2.5\cdot10^{-4}`$, and the best call gap at most about $`0.010`$. A finer scan by the second referee found about $`2.7\cdot10^{-4}`$ for the cool-off, near $`\gamma=0.36,\ c=0.039`$, also uncertified. For $`\gamma=1/2`$, where staying earns 0.5:

| Cost of a change | Best with two channels | Three: best call gap | Three: best cool-off | Three: optimum | Upper limit $`G`$ for any number |
|---|---|---|---|---|---|
| 0.005 | 0.72189 | 0.83768 | 0.84349 | 0.84356 | 0.990 |
| 0.05 | 0.64466 | 0.72847 | 0.73847 | 0.73868 | 0.900 |
| 0.125 | 0.57072 | 0.61669 | 0.62348 | 0.62369 | 0.750 |
| 0.2 | 0.52099 | 0.53641 | 0.53867 | 0.53877 | 0.600 |

At $`c=0.125`$ the best cool-off loses about $`2.1\cdot10^{-4}`$ and the best call gap about $`7\cdot10^{-3}`$. In practice a cool-off is good enough here.

### Theorem 4: how fast more channels help

Let $`g_n`$ be the best average with $`n`$ channels. On the earlier page the referee showed that $`g_n`$ never exceeds, and tends to,

```math
G=1-\frac{(1-\gamma)c}{\gamma^2}.
```

For fixed $`\gamma`$ and $`0<c<\gamma^2`$, as $`n\to\infty`$,

```math
G-g_n\ \sim\ \frac{(1-\gamma)c}{\gamma^2}\left(\frac{2(1-\gamma)}{2-\gamma}\right)^{n-1}.
```

Any fixed cool-off time $`\sigma>\gamma\log\bigl(2(2-\gamma)/(1-\gamma)\bigr)`$ has the same leading term. This condition is sufficient, and we do not claim that it is necessary.

**This is not an estimate for small $`n`$.** The approach is slow. In the referee's uncertified simulations with $`\gamma=1/2`$ and $`c=1/8`$, the loss of cool-off rules was 1.1 to 4.4 times the leading term for $`n`$ up to 14, depending on the cool-off time. It came to $`1.00\pm0.03`$ times only at $`n=40`$, for the cool-off $`1.5\gamma`$. That one lies outside the proved condition, which at $`\gamma=1/2`$ asks for more than $`1.79\gamma`$. For $`2.5\gamma`$, inside it, the ratio at $`n=40`$ was $`1.07\pm0.05`$. For other parameters the ratio can also be well below 1 at small $`n`$.

### Theorems 5 and 6: channels with different speeds

Now let channel $`i`$ recover at rate $`u_i`$ and fail at rate $`v_i`$, and put $`k_i=1/(u_i+v_i)`$. A large $`k_i`$ means a slow channel.

**Theorem 5.** If all channels are good the same fraction $`a`$ of the time and $`k_1\ge k_2\ge\cdots`$, staying forever is optimal exactly when $`c\ge c_*=a(k_1+k_2)/2`$.

**The largest belief can mislead.** Take three channels with rates $`(u,v)=(1,1),(1,1),(10,10)`$ and $`c=1/5`$. Each is good half of the time. Every rule that always goes to the largest belief earns at most $`1/2`$, which staying earns as well. Alternating between the two slow channels earns at least $`1/2+1/140`$.

The reason is speed. The belief of the fast channel recovers first, so a rule that follows the largest belief cannot keep alternating between the two slow channels: among any three changes in a row, one goes to the fast channel or is a change that gains nothing. But a fast channel, once found good, soon turns bad again, and the fee is hardly repaid.

#### The choice of destination fails by itself

The written proof of the example assumes that the rule never leaves a good channel. The referee removed this assumption and found a family of examples.

> **Proposition** (written by the first referee, proved again by the second). Let $`n\ge3`$, let all channels be good the same fraction $`a`$ of the time, and let $`k_1=k_2=k>\kappa=k_3\ge\cdots\ge k_n`$. If
>
> ```math
> \frac{a(2k+\kappa)}3\ \le\ c\ <\ ak,
> ```
>
> then every rule that always goes to a largest belief earns at most $`a`$, even if it may leave good channels. Alternating between the two slow channels earns strictly more than $`a`$.

In the example the range is $`7/40\le c<1/4`$. The [proof](audit-opus/EXTENSION.md) is one page.

**Theorem 6.** For arbitrary positive rates, a recursion like the one behind Theorem 1 gives the best average and an optimal rule, also under discounting. It gives no simple order for the channels.

## Why it works

* **Where to go.** Compare two hidden channels with beliefs $`q\le p`$. The recursion keeps one inequality alive at every step: trying $`p`$ first is at least as good as trying $`q`$ first. The difficulty is that the waiting time is also optimized. The key is what happens at belief 1: moving from a bad channel to one known to be good gains exactly the difference in value minus the fee. This equality survives every step, and convexity carries it to all other beliefs.
* **When to go.** If a timer were optimal, the value would have to satisfy equations along the whole edge where the timer runs out. Computing its curvature at one corner in two ways gives a contradiction. The last step is a sign check of three polynomials with whole-number coefficients.
* **Many channels.** A loss comes from returning to a channel too early, before it has forgotten that it was bad. The chance of that is a product over the $`n-1`$ visits in between, each contributing the factor $`2(1-\gamma)/(2-\gamma)`$ on average.
* **Different speeds.** Add a bonus for the state of the selected channel. Any three changes in a row that follow the largest belief gain at most $`21/40`$ in the example, and cost $`24/40`$.

## What Lean proves and what it does not

[Order.lean](lean/Order.lean) has seven theorems, checked by Lean 4.33.1 with Mathlib, with only the three standard axioms. They are the algebra behind Theorems 1 and 2: how the key inequalities pass through a wait and through a change, and why the largest belief then wins. Properties of the value, such as convexity, are assumptions there.

Everything else is proved on paper only: that the recursion satisfies the assumptions, the random process, the limits, the optimality of the rule, and all of Theorems 3 to 6. [CHECKS.md](CHECKS.md) matches the Lean statements with the proof.

## Credit

* **The model, both timers and the question** are from Jiesen Wang, Yoni Nazarathy and Thomas Taimre, [*The value of information and efficient switching in channel selection*](https://doi.org/10.1017/S0269964822000286), *Probability in the Engineering and Informational Sciences* 37(4) (2023), 907–927. We read [arXiv:2101.03888v2](https://arxiv.org/abs/2101.03888v2). **We did not compare the journal text, which is behind a paywall, line by line.**
* **Partly known, Theorem 1.** They already observe that never leaving a good channel and going to the largest belief gives a fixed cycle. They assume these rules. New here is that nothing is lost by assuming them, and the discounted version.
* **Partly known, Theorem 3.** They already report numerically that cool-off beats call-gapping for three or more channels. So it was already apparent that the call gap is not best. New here is a proof, and that cool-off is not optimal either.
* **Not found earlier, Theorem 4.** The value $`G`$ is theirs, for an approximate model in which every new channel is fresh. We found no earlier formula for the loss with finitely many channels. Geometric bounds are known in related models, for example from Zhao, Krishnamachari and Liu.
* **Not found earlier, the example with unequal speeds.** That greedy choices can fail although all channels are good equally often was seen before in a different model, by Asanjarani and Nazarathy.
* **The proposition, the numerical tables and the simulations** are the referee's.

The search was limited, and we do not claim to be first. Details and further credit are in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* Theorem 3 is only about three channels. For four or more we expect the same but have no proof, see [CONJECTURES.md](CONJECTURES.md).
* The best rule is given by a recursion, not by a formula, and we give no certified table of thresholds.
* All results need known rates and independent channels.
* Theorem 4 holds for fixed $`\gamma`$ and $`c`$. Nothing is claimed when $`c`$ approaches 0 or $`\gamma^2`$ together with $`n\to\infty`$.

## Running the checks

From this folder, run `bash verify.sh`. The Python programs in it need only the standard library. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. Without them the script says that the Lean step was skipped.

| Command | What it checks |
|---|---|
| `python3 checks/check_grid.py` | The finite recursion with $`n=2,\dots,5`$ in exact fractions: 33,480 comparisons, always in favour of the largest belief and of staying on good. |
| `python3 checks/check_timing.py` | The signs of the three polynomials that finish Theorem 3. |
| `python3 checks/audit_timing.py` | The same signs by a second method that starts from the derivatives. |
| `python3 checks/family_blocks.py` | The bound on three changes behind the proposition, exactly, on 397,266 blocks, and that rules with other destinations break it. By the page builder. |
| `bash lean/check.sh` | Compiles the Lean file, compares the axioms, and confirms that Lean rejects a false, doubled bound. |
| `bash verify.sh` | All of the above. |

These programs test finite cases or finite algebra. The theorems rest on the written proofs.

`checks/family_lattice.c` is the page builder's floating-point test of the proposition for other parameters, with its output in `family_lattice.log`. The programs in `audit-opus/` are the referee's. Neither is part of `verify.sh`. The C programs need a C compiler, `contin3.py` and `crosscheck.py` need numpy and scipy, and `timing_algebra.py` needs sympy. Their output is in the `.log` files. The table of timers comes from `contin3.log`, and the ratios for Theorem 4 from `simrate.log` and `simrate_large.log`.
