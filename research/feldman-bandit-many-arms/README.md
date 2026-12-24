# Which slot machine should you play if you want at least k wins?

> **Checking status (24 December 2026): AI-generated, read by one AI referee, no human review.** An AI agent (Claude) wrote the [proofs](proof.md). One fresh AI referee (Claude) read every line and wrote programs of its own. It found no error in the proof, one false side claim and some wording to correct; this is done. A separate AI audit looked for prior work. The case of finitely many pay-offs is [checked in Lean](lean/README.md). The page has not been re-checked on our other machine yet.

A row of slot machines stands in front of you. One of them is better than the others, and you do not know which. You know how often a good and a bad machine wins, and for each machine you have a chance that it is the good one. You play $`n`$ times and want at least $`k`$ wins. After every play you update the chances.

**Is it best always to play the machine that is most likely to be the good one? Yes, for every number of machines, every $`n`$ and every $`k`$.** The same is true if one machine is *worse* than the others: then always play the machine that is least likely to be the bad one. If several machines are equally likely, take any of them.

This is not obvious. The rule looks only at the next play. It does not try a second machine to learn something for later, and it ignores how many wins are still missing.

Nouiehed and Ross conjectured both halves in 2018. The case of two machines was already known, and so were $`k=1`$ and $`k=n`$, see [who proved what](#who-proved-what).

**Links:** [proofs](proof.md) · [Lean proof](lean/README.md) · [prior work and credit](PRIOR_WORK.md) · [open questions, and an addition on priors](CONJECTURES.md) · [referee report](audit/AUDIT.md)

## An example with three machines

The good machine wins with chance $`3/4`$, each of the two others with chance $`1/4`$. Machine 1 is the good one with chance $`1/2`$, machine 2 with chance $`1/3`$, machine 3 with chance $`1/6`$. You have three plays and want at least two wins.

![Decision tree of the best play](figures/example.svg)

* **First play: machine 1.** It wins with chance $`\tfrac12\cdot\tfrac34+\tfrac12\cdot\tfrac14=\tfrac12`$.
* **After a win** the chances are $`\tfrac34,\tfrac16,\tfrac1{12}`$. Stay with machine 1. If the second play loses, the chances are back at $`\tfrac12,\tfrac13,\tfrac16`$. Stay again.
* **After a loss** the chances are $`\tfrac14,\tfrac12,\tfrac14`$. Switch to machine 2. If it wins, stay there.

The chance of at least two wins is

```math
\tfrac5{16}+\tfrac3{32}+\tfrac5{32}=\tfrac9{16}.
```

A strategy names a machine for every list of earlier results. Here there are $`3^7=2187`$ strategies. A program tries all of them, and none does better than $`9/16`$. For comparison:

| Strategy | Chance of at least two wins |
|---|---|
| Always the likeliest machine | **9/16** = 0.5625 |
| Start with machine 2, then play as well as possible | 35/64 = 0.5469 |
| Always machine 1 | 1/2 |
| Start with machine 3, then play as well as possible | 15/32 = 0.4688 |
| Always the second likeliest machine | 11/32 = 0.3438 |

**One bad machine.** Now let one machine win with chance $`1/4`$ and the two others with $`3/4`$. The machines 1, 2, 3 are the bad one with chance $`1/2,1/3,1/6`$. The rule starts with machine 3 and reaches $`3/4`$. Again no strategy does better. The best that a start with machine 1 or machine 2 allows is $`67/96`$ or $`47/64`$.

## The general statement

Every arm is good or bad. A good arm pays amounts with law $`F`$, a bad arm with law $`G`$. You start with a fund $`u`$, play $`n`$ times, and want the largest expected value of $`\phi(\text{final fund})`$, where $`\phi`$ is a utility function of your choice. "At least $`k`$ wins" means: a win pays 1, a loss pays 0, and $`\phi`$ is 1 from $`k`$ on and 0 below.

> **Theorem.** Suppose that from every fund $`u`$ one play of the good law is at least as good as one play of the bad law:
>
> ```math
> E\,\phi(u+X^F)\ge E\,\phi(u+X^G)\qquad\text{for every }u.\qquad\text{(C)}
> ```
>
> Suppose further that the types of the arms are independent, or independent and then conditioned or reweighted on the number of good arms. Then always playing an arm that is most likely to be good is best among all strategies, for every number of arms, every $`n`$ and every starting fund.

* Exactly one good arm, or exactly one bad arm, with *any* chances for the arms, is a special case.
* $`F`$ and $`G`$ may be any two laws, also continuous ones, as long as the expectations exist. The utility need not be increasing.
* The condition (C) is due to Chen, Lin and Zhang. It cannot be dropped: if it fails at some fund, the rule fails for a single play from there, for every prior on one good arm that is not uniform.
* The rule knows neither $`n`$ nor $`\phi`$. So it is also best for discounted sums, and for a number of plays that is random but independent of the game.

The exact form, with the integrability conditions, is in [proof.md](proof.md#1-statement).

## Where the rule fails

**An arbitrary prior on two bad machines.** Take four machines, exactly two of them bad. Good machines always win, bad ones win with chance $`2/3`$. You play twice and want at least one win. The bad pair is $`\{1,3\}`$ or $`\{2,3\}`$ with chance $`3/9`$ each, and $`\{1,4\}`$, $`\{2,4\}`$ or $`\{3,4\}`$ with chance $`1/9`$ each. Machine 4 is the likeliest good one. Starting with it reaches the goal with chance $`80/81`$. But machines 1 and 2 are never both bad. Playing one and then the other always reaches the goal.

If the number of good machines may vary, three machines are enough: $`5/6`$ against 1, see [proof.md](proof.md#42-three-arms-if-the-number-of-good-arms-may-vary).

**Stopping early.** The theorem is about exactly $`n`$ plays. If you may stop when you like, the rule can fail even with two machines and two plays:

* The good machine pays $`+2`$ with chance $`2/3`$ and $`-1`$ with chance $`1/3`$.
* The bad machine pays $`+1`$ with chance $`1/3`$ and $`-1`$ with chance $`2/3`$.
* Machine 1 is the good one with chance $`2/3`$, otherwise machine 2 is.
* You start with 0, may play at most twice, may stop at any time, and want to end with at least 1.

After a gain you stop. After $`-1`$ only the pay-off $`+2`$ helps, so you then play the machine that is now more likely to be good.

| | First play gives a gain | Second play saves you | Total |
|---|---|---|---|
| Start with machine 1, the likeliest | 5/9 | 4/9 · 1/3 | **19/27** |
| Start with machine 2 | 4/9 | 5/9 · 8/15 | **20/27** |

Machine 2 gains less often, but a loss there tells you more: machine 1 is then good with chance $`4/5`$. After a loss at machine 1 both are equally likely. If you must play twice, both starts give $`18/27`$. If a play never costs anything (pay-offs 0 and 1, and a utility that never falls), stopping early does not help, and the theorem applies.

Games that end as soon as a goal or ruin is reached are not covered. Berry and Fristedt (1980) showed that such rules can fail there.

## Why it is true

**Regret.** Call the *regret* of an arm what you lose by playing it now and playing as well as possible afterwards, compared with the best play. We must show that the likeliest arm has regret 0.

**Interchange of two plays.** Playing arm $`k`$ and then arm $`i`$ is worth the same as playing $`i`$ and then $`k`$. If we subtract this common value, the difference between starting with $`k`$ and starting with $`i`$ becomes a difference of two regrets with one play less. One is the regret of $`i`$ after a result of $`k`$, the other the regret of $`k`$ after a result of $`i`$. So statements about $`n`$ plays follow from statements about $`n-1`$ plays.

**Three statements, proved together** by induction on the number of plays. The odds of an arm are its chance to be good, divided by its chance to be bad.

1. *Rule.* The arm with the largest odds has regret 0.
2. *Monotonicity.* The regret of an arm falls (or stays) when its own odds rise. It rises (or stays) when the odds of another arm rise.
3. *Cross-comparison.* Take two situations with the same third arms. In the first your arm is weaker and its rival stronger than in the second. Then the first regret minus the second rises (or stays) when the odds of a third arm rise, as long as no third arm beats your arm in the second situation.

With two arms there is no third arm, and statement 3 is not needed. With three or more arms, the odds of the third arms enter every regret. Statement 3 is what keeps them under control. It is false without its last condition, and the programs show this.

## Who proved what

* **Nouiehed and Ross** ([J. Appl. Probab. 55 (2018), 318–324](https://doi.org/10.1017/jpr.2018.19)): the conjecture for any number of arms, and the proof for $`k=1`$ and $`k=n`$, and for $`k=n-1`$ with two arms. We read only the abstract.
* **Chen, Lin and Zhang** ([J. Appl. Probab. 61 (2024), 121–136](https://doi.org/10.1017/jpr.2023.24), [arXiv:2206.00821](https://arxiv.org/abs/2206.00821)): everything for two arms, for general pay-off laws and utilities. The condition (C) is theirs, and they showed that it is necessary.
* **Feldman** (1962) and **Rodman** (1978): the expected number of wins.
* **Banks and Sundaram** (1992): independent arms, expected discounted reward, no end.
* **We found no earlier proof for:** three or more arms with $`2\le k\le n-1`$, and the general statement for three or more arms.

We found no earlier proof for three or more arms beyond the cases above. We could not read Rodman's paper in full, so we make no claim of novelty for the expected number of wins with several good arms. The references, what we read of each, and what we did not search are in [PRIOR_WORK.md](PRIOR_WORK.md).

## The limits

* **What Lean checks:** both halves of the conjecture for every number of arms, $`n`$ and $`k`$; the general statement for one special arm and finitely many pay-offs; and several good arms with finitely many pay-offs, if a bad arm can produce every pay-off and no arm is surely good.
* **What Lean does not check:** continuous pay-off laws, the corollary on discounting and random numbers of plays, randomised strategies, and the examples in which the rule fails. These are on paper, and the examples are also checked by programs.
* **The weakest step** is that the Lean definitions say what is meant. They are short, and [a table](lean/README.md#definitions) puts each beside its meaning. For continuous laws it is the limit argument in [section 3 of proof.md](proof.md#3-removing-the-two-restrictions).
* **It is a model.** The two laws are known, and only the types of the arms are unknown. The page is not advice on clinical trials, gambling or experiments.

## What is open

* Stopping allowed: for which pay-off laws and utilities does the rule hold? *Added on 24 December 2026:* for independent arms with linear or exponential utility the rule with a stopping threshold is best, and examples with other utilities fail; see [the page on priors](../bandit-which-priors/).
* Which priors on the set of good arms make the rule best? *Added on 24 December 2026:* for three arms and strictly positive weights this is now answered exactly, and for more arms there is a necessary condition; see [the page on priors](../bandit-which-priors/).
* Arms with more than two possible pay-off laws.

[CONJECTURES.md](CONJECTURES.md) says a little more. It also contains a description of the priors in the theorem, written by the referee.

## Running the checks

You need Python 3.10 or newer and g++ with C++17 on a 64-bit system. No other packages and no network are used.

```
bash verify.sh                                  # about two minutes, below 3 GB, without Lean
FC=/path/to/project bash verify.sh full         # longer runs and the Lean check, about four minutes
```

The programs

* try all strategies in the examples above, with exact fractions, and draw the picture;
* compare the rule with the best strategy in 4,898 cases (up to 12 arms, up to 12 plays), with exact integers and with every tie followed; a second program confirms 4,886 of them from full histories;
* test the two formulas and the three statements of the proof on random examples;
* run four programs of the referee;
* change statements on purpose, for example "the player may stop" or "play the second likeliest arm", and require that they are rejected.

These runs support the proof. They do not replace it. What each program does is written at its top; ours are in [checks/](checks), those of the referee in [audit/](audit).
