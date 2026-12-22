# When to switch between unreliable channels: two optimal rules

> **Checking status (22 December 2026):** AI-generated, read by two separate AI referees, no human review. The first found no error in the mathematics and asked for corrections to credit and wording, all applied. Re-checked on our other machine by a separate AI session, on the corrected text: it re-derived all three theorems and found no error. That session did not read the Lean statements, only compiled the file, and did not open the paper. Lean checks part of the argument, listed below.

**You use one of several channels that turn good and bad at random, and every change of channel costs something. When should you change?** Wang, Nazarathy and Taimre proposed simple rules and conjectured in two cases that no other rule does better. We prove both conjectures. If you see all channels, their rule is best among all policies, for every number of channels. If you see only the channel you are using and there are two, their timer rule is best at every positive cost. We also show that staying forever is best at and above their threshold cost, for any number of channels when only the current one is seen.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proofs](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md) · [the referee's extension](audit-opus/EXTENSION.md)

## In plain words

Each channel is either *good* or *bad*. You earn 1 per unit of time while the channel you use is good, and nothing while it is bad. The channels change on their own, independently, and each is good a fraction $`\gamma`$ of the time. The unit of time is the average time a bad channel needs to turn good. Every change of channel costs $`c`$. You want the largest long-run average of earnings minus costs.

**If you see all channels,** the answer is as simple as one could hope. For $`c<\gamma`$, leave a bad channel as soon as some other channel is good, and otherwise stay. For $`c\ge\gamma`$, never change.

**If you see only the channel you are using,** changing is a gamble, because the new channel may be bad too. It is also how you learn about it. The longer a channel has been out of sight since you left it bad, the more likely it has recovered. The timer rule is: after each change wait at least a time $`\tau`$, then leave as soon as your channel is bad. With two channels and $`0<c<\gamma^2`$, the paper gives an equation for the best $`\tau`$. We show that no cleverer rule beats it, including rules that use the whole history, rules that toss coins, and rules that leave a good channel to look at the other. For $`c\ge\gamma^2`$, never change.

### Example

Two channels that are good 40% of the time ($`\gamma=0.4`$). Staying with one forever earns 0.4.

| Cost of a change | Best average, both seen | Best average, one seen | Minimum wait after a change, one seen |
|---|---|---|---|
| 0.02 | 0.628 | 0.556 | 0.232 |
| 0.05 | 0.610 | 0.501 | 0.424 |
| 0.08 | 0.592 | 0.462 | 0.628 |
| 0.12 | 0.568 | 0.424 | 1.013 |
| 0.16 | 0.544 | 0.400 | never switch |
| 0.30 | 0.460 | 0.400 | never switch |
| 0.40 | 0.400 | 0.400 | never switch |

Seeing both channels makes changes worthwhile up to the cost 0.4. Seeing one, they pay only below $`0.4^2=0.16`$. The rewards and waits come from the paper's formulas. What the proof adds is the word "best".

## Exact statements

The source is Jiesen Wang, Yoni Nazarathy and Thomas Taimre, [*The value of information and efficient switching in channel selection*](https://doi.org/10.1017/S0269964822000286), *Probability in the Engineering and Informational Sciences* 37(4) (2023), 907–927. **We read [arXiv:2101.03888v2](https://arxiv.org/abs/2101.03888v2), not the full text of the journal version.** Section, theorem and equation numbers refer to arXiv v2. The two conjectures are, in §3,

> we conjecture that π* is optimal in Case I for any n

and, in §6,

> We conjecture that for n = 2 call-gapping (equivalent to cool-off) is optimal in the case of partial observation.

**Model.** There are $`n`$ independent channels. Each turns good at rate $`1`$ and bad at rate $`(1-\gamma)/\gamma`$, with $`0<\gamma<1`$. The reward is

```math
\liminf_{T\to\infty}\frac1T\,\mathbb E\left[\int_0^T(\text{state of the selected channel})\,ds-c\,N_T\right],
```

where the state is 1 or 0 and $`N_T`$ counts changes up to time $`T`$, with $`c\ge0`$.

**All policies** means every rule that does not look into the future. It may use the whole observed history and extra randomness, react at once to what it sees, and leave good channels. The number of changes in a bounded time must be finite. The initial states do not matter.

**Every change is charged, including consecutive changes at one instant.** This is our reading of the paper's cost rule, which counts instants at which the selection changes. Without it, changing there and back at one instant would reveal the hidden channel for free.

### Theorem 1: all channels observed

For every finite $`n\ge1`$ and every $`c\ge0`$, the rule of Theorem 2.1 of the paper is optimal among all policies. That is, if $`c<\gamma`$, change from a bad to a good channel whenever possible and otherwise stay. If $`c\ge\gamma`$, never change. The optimal reward is

```math
h+\left(1-\frac h\gamma\right)\left[1-(1-\gamma)^n\right],\qquad h=\min(c,\gamma).
```

This is the paper's reward formula, written in one line.

### Theorem 2: two channels, only the selected one observed

Let $`n=2`$ and $`0<c<\gamma^2`$. The timer rule with the gap $`\tau^*`$ from equation (2) of the paper is optimal among all policies. With $`r=e^{-\tau^*/\gamma}`$, equation (2) becomes

```math
\gamma^2-c=\frac{2\gamma^2r\,[1-(1-\gamma)\log r]}{2-\gamma+\gamma r^2},
```

which has exactly one solution in $`0<r<1`$. The optimal reward is the paper's expression (15) at this gap, which simplifies to

```math
\gamma+\frac{2\gamma(1-\gamma)r}{2-\gamma+\gamma r^2}.
```

**Zero cost.** At $`c=0`$ the optimal reward is $`1-(1-\gamma)^2`$. Equation (2) then has the solution $`\tau^*=0`$, which Theorem 2.2 of the paper allows by asking for a non-negative solution. Section 2 defines call-gapping only for $`\tau>0`$, and §4 obtains the zero-cost value as a limit $`\tau\to0`$. The paper's value is correct as a limit, and no positive constant gap attains it. A policy that decides more and more often does: split the time interval $`[j,j+1)`$ into $`j+1`$ equal parts, and at the start of each part change once if the current channel is bad.

### Theorem 3: when staying is best

Theorem 2.2 of the paper states the threshold $`\gamma^2`$ for every $`n\ge2`$ when staying is compared with its two timer families, call-gapping and cool-off. We show that it is the threshold against all policies: if only the selected channel is observed, then for every finite $`n\ge2`$ staying forever is optimal exactly when $`c\ge\gamma^2`$. Its reward is $`\gamma`$.

## Why it works

Give the current situation a bonus value and add it to the earnings. If the bonus is bounded it does not change the long-run average. If it is chosen well, neither waiting nor changing can ever push the total above the claimed average.

* **All channels seen.** The bonus is $`\min(c,\gamma)`$ while the selected channel is good. A change gains at most this bonus, which is at most the cost.
* **Only one of two seen.** The bonus depends on the current state and on the probability $`p`$ that the hidden channel is good. We write it down explicitly. The delicate case is leaving a good channel just to look. A comparison of slopes reduces it to $`p=1`$, where such a change loses exactly $`c`$.
* **Staying.** The bonus adds up how far the probability of each hidden channel lies above $`\gamma`$. A change then gains at most $`\gamma^2`$.

## What was known and what is new

**Known, due to Wang, Nazarathy and Taimre:**

* All channels seen: the rule, its reward for every $`n`$, and a proof that it is optimal for two channels. For 2 to 8 channels they also report checks by computer algebra, and write that they "essentially have a proof" there.
* Only the selected channel seen: equation (2), the reward (15), the best gap within the two timer families for two channels, and the cutoff $`\gamma^2`$ against those families for every $`n\ge2`$.
* One half of Theorem 3 follows from their formulas. Below $`\gamma^2`$ a long enough gap with two channels already beats staying, and further channels can be ignored. That no positive gap is best at zero cost also follows from their formulas.

**New here, as far as we found:** the comparison with all policies.

* Theorem 1 for every number of channels.
* Theorem 2 for two channels.
* The other half of Theorem 3: at and above $`\gamma^2`$ no policy beats staying, for any number of channels.

We found no earlier proof of these three statements. The search had gaps, listed in [PRIOR_WORK.md](PRIOR_WORK.md), and we do not claim to be first.

**A remark on §4 of the paper.** The single root of equation (2) is derived there from the statement that the left side $`f(\tau)`$ has $`f'(\tau)<0`$; very close to $`\tau=0`$ the sign is in fact positive when $`c>0`$, since $`f'(0)=2c(2-\gamma)/\gamma`$, but the paper's conclusion of a single root is still true, and [§2.2 of the proof](proof.md#22-cost-and-threshold-for-two-channels) gives an argument for it.

## An extension by the referee

The authors also study an approximate model for many channels, labelled $`n=\infty`$, in which every new channel is good with probability $`\gamma`$. Its reward under their rules is

```math
G(c)=1-\frac{(1-\gamma)\min(c,\gamma^2)}{\gamma^2}.
```

In [EXTENSION.md](audit-opus/EXTENSION.md) the referee proves that no policy earns more than $`G(c)`$ with any finite number $`n\ge2`$ of partly observed channels, and that the best reward tends to $`G(c)`$ as $`n`$ grows. **This part was proved by the referee.** The second referee, who had not read that proof, proved the same statement in a different and shorter way: see [extension-second-proof.md](extension-second-proof.md). Nobody has yet reviewed the text of EXTENSION.md itself. No search for earlier work was made for this part.

## How it was checked

* **The first AI referee** re-derived the displayed formulas of the proof by hand and read arXiv v2 for the statements. The referee also solved the problem numerically with separate programs, for two to five fully observed channels and for two partly observed ones. The values agreed with the formulas. See the [report](audit-opus/AUDIT.md).
* **The second AI referee**, on our other machine, re-derived the proofs. Its own programs compared the formulas with exact decision problems for one to five fully observed channels (100 parameter pairs) and with time-grid policies for two partly observed channels (35 pairs). No policy did better than the claimed optimum.
* **Lean 4 with Mathlib** checks, for all $`0<\gamma<1`$ and $`0<c<\gamma^2`$, that the equation for $`r`$ has exactly one solution in $`(0,1)`$, and that explicit differentiable bonus functions satisfy all the pointwise equations and inequalities needed for Theorem 2. It also checks three scalar inequalities: two for Theorem 1 and the bound on a change used for Theorem 3.
* **Lean does not cover** the random process, the probabilities given the observed history, the average reward, that the rules attain the value, the waiting inequality for Theorem 3, or anything at $`c=0`$. These are proved on paper only. See [lean/faithfulness.md](lean/faithfulness.md).
* **Exact fractions** confirm Theorem 1 in 15 cases, with $`n\in\{2,3,10,30,100\}`$, $`\gamma=2/5`$ and $`c\in\{1/5,2/5,3/5\}`$. The proof does not depend on them.

## Limits

* This page does not find the best rule for three or more channels of which only the current one is seen, when $`c<\gamma^2`$. A [later page](../channel-switching-many-channels/README.md) does: a fixed cycle, with a moment to leave given by a recursion. See also [CONJECTURES.md](CONJECTURES.md).
* On this page all channels have the same known rates. The [later page](../channel-switching-many-channels/README.md) also treats different known rates. Unknown rates remain open.
* The results are about the long-run average. Over a short time a different rule can be better. For example, a single change can pay at a cost slightly above $`\gamma^2`$ if the other channel was good a moment ago.
* We did not repeat the authors' computer-algebra checks.

## Running the checks

From this folder, run `bash verify.sh`. The Python programs need Python 3 and only its standard library. The Lean step needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | The 15 exact cases of Theorem 1. It lists all natural events and changes, checks each inequality, and computes how often the rule changes channel (24/25 times per unit of time for $`n=3`$, $`c=1/5`$). |
| `python3 checks/mutate.py` | The same, and that three altered files are rejected. |
| `python3 checks/build.py FILE` | Writes the 15 cases again into `FILE`. |
| `python3 checks/example.py` | Rebuilds the example table above and compares it with this page. |
| `bash lean/check.sh` | Compiles the Lean file with the referee's restatement of equation (2), checks that only the axioms `propext`, `Classical.choice` and `Quot.sound` occur, and that Lean rejects an altered reward. |
| `bash verify.sh` | All of the above. |

The referee's six Python programs in `audit-opus/` are not part of `verify.sh`. They need numpy and scipy, print their findings, and take a few minutes together. Their output is in [results.log](audit-opus/results.log).
